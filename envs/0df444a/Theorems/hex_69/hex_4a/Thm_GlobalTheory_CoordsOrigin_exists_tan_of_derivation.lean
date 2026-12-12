-- Prove2me | Theorems.hex_69.hex_4a.Thm_GlobalTheory_CoordsOrigin_exists_tan_of_derivation
-- name    : GlobalTheory.CoordsOrigin.exists_tan_of_derivation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:49:04.961009+00:00
-- url     : https://prove2.me/theorems/694a3cc3-20ab-54b3-9b17-644f41ece689
-- title:
--   Coords Origin: exists tan of derivation
-- statement:
--   The Coords Origin construction uses the exists tan of derivation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTangentVectorOfOriginDerivation.lean#L40-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTangentVectorOfOriginDerivation.lean#L40-L84

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_fe.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalRingDualNumber
import Definitions.hex_b4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeStalkEvalAtOriginOriginStalkConstants
import Definitions.hex_1d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecMapFromSpecStalkOriginCompStructureEq
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentVectorOfOriginDerivation
import Theorems.hex_c1.hex_72.Thm_GlobalTheory_ThetaFn_IsPullConst_origin
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat GlobalTheory.FormalOrigin
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CoordsOrigin
noncomputable section
open GlobalTheory GlobalTheory.CoordsOrigin

theorem GlobalTheory.CoordsOrigin.exists_tan_of_derivation (R : Type) [CommRing R] [IsLocalRing R] (G : Over (Sp R)) [GrpObj G]
    [IsCommMonObj G] (D : G.left.presheaf.stalk (origin G) → R) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = evO G x * D y + evO G y * D x) (hc : ∀ r, D (constO G r) = 0) :
    ∃ v : TanM (𝟙 (Sp R)) G, ∀ f, tanDer G v f = D f := by sorry
