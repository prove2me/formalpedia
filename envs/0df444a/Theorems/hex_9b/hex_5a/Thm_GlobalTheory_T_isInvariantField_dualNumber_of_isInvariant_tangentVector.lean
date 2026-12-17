-- Prove2me | Theorems.hex_9b.hex_5a.Thm_GlobalTheory_T_isInvariantField_dualNumber_of_isInvariant_tangentVector
-- name    : GlobalTheory.T.isInvariantField_dualNumber_of_isInvariant_tangentVector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:43:19.038945+00:00
-- url     : https://prove2.me/theorems/9b5a808a-bfa2-5a26-b7cb-6b0eadcb8080
-- title:
--   T: is Invariant Field dual Number of is Invariant tangent Vector
-- statement:
--   The T construction uses the is Invariant Field dual Number of is Invariant tangent Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInvariantFieldDualNumberOfIsInvariantTangentVeStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInvariantFieldDualNumberOfIsInvariantTangentVeStatement.lean#L15-L16

import Mathlib
import Definitions.hex_e1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvariantFieldDualNumberOfIsInvariantTangentVe
import Mathlib
import Definitions.hex_93.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDerivativesCoboundaryCoeffsMemMaximalIdeal
import Definitions.hex_7a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallField
import Definitions.hex_12.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvariantFieldDualNumberOfIsInvariantTangentVeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isInvariantField_dualNumber_of_isInvariant_tangentVector : ∀ (K : Type) [Field K] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A] (v : TanM (𝟙 (Sp K)) A) (u : epsR K ⟶ A) (dd : Fld A.left), u.left = (tv v).left → IsTangent u → IsInv A v dd → GlobalTheory.KS.IsInvDer u dd := by sorry
