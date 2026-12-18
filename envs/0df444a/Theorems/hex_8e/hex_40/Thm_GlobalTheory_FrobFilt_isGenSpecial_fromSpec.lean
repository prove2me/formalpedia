-- Prove2me | Theorems.hex_8e.hex_40.Thm_GlobalTheory_FrobFilt_isGenSpecial_fromSpec
-- name    : GlobalTheory.FrobFilt.isGenSpecial_fromSpec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:30:16.51465+00:00
-- url     : https://prove2.me/theorems/8e40f101-a134-51e1-bcba-64e2e63af2f5
-- title:
--   Frob Filt: is Gen Special from Spec
-- statement:
--   The Frob Filt construction uses the is Gen Special from Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelFrobeniusNoEmbedding.lean#L30-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelFrobeniusNoEmbedding.lean#L30-L59

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_d3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExistsStatement
import Definitions.hex_89.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelFrobeniusNoEmbedding
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.FrobFilt
open TopologicalSpace
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : GlobalTheory.Vert.Model O}

theorem GlobalTheory.FrobFilt.isGenSpecial_fromSpec {W : B.X.Opens} (hW : IsAffineOpen W) [Nonempty W] {a : Γ(B.X, W)}
    (ha : a ≠ 0) (hD : B.X.basicOpen a = W ⊓ B.gen) (q : PrimeSpectrum Γ(B.X, W))
    (hq : q.asIdeal.height = 1) (haq : a ∈ q.asIdeal) : IsGenSpecial B (hW.fromSpec q) := by sorry
