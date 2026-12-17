-- Prove2me | Theorems.hex_91.hex_c4.Thm_GlobalTheory_FieldBC_deriv_eq_zero_of_closure
-- name    : GlobalTheory.FieldBC.deriv_eq_zero_of_closure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:59:29.709346+00:00
-- url     : https://prove2.me/theorems/91c4e470-18dc-56bb-947c-0a58851a3883
-- title:
--   Field BC: deriv eq zero of closure
-- statement:
--   The Field BC construction uses the deriv eq zero of closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVectorFieldPullbackBaseChangeDerivation.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVectorFieldPullbackBaseChangeDerivation.lean#L73-L82

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_94.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecVectorFieldOfDualNumberSection
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldAffineOpenTransport
import Definitions.hex_17.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationFibreProductAffineCompatibleStatement
import Definitions.hex_c4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreProductAffineOpenClosureLegsEqTopStatement
import Definitions.hex_3a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorFieldsEqOnSubopensOfEqAffineStatement
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldGluedOpenCoverStatement
import Definitions.hex_27.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldPullbackBaseChangeDerivation
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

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
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FieldBC

theorem GlobalTheory.FieldBC.deriv_eq_zero_of_closure {B : Type} [CommRing B] (Δ : Derivation ℤ B B) (S : Set B)
    (hS : Subring.closure S = ⊤) (h : ∀ x ∈ S, Δ x = 0) (x : B) : Δ x = 0 := by sorry
