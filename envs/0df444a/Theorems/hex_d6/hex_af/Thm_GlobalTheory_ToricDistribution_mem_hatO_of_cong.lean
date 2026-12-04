-- Prove2me | Theorems.hex_d6.hex_af.Thm_GlobalTheory_ToricDistribution_mem_hatO_of_cong
-- name    : GlobalTheory.ToricDistribution.mem_hatO_of_cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:46:35.985072+00:00
-- url     : https://prove2.me/theorems/d6af8330-f4c7-5deb-a506-3f09251f64fc
-- title:
--   Toric Distribution: mem hat O of cong
-- statement:
--   The Toric Distribution construction uses the mem hat O of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsHeckeLOfHasInf.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsHeckeLOfHasInf.lean#L30-L47

import Mathlib
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Definitions.hex_ee.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlacesBelowSplitCoprimeConductorOfAdmissible
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.ToricDistribution
open GlobalTheory.Mem.TupHecke
variable {E : Type} [Field E] [NumberField E] {c : Ideal (OF E)} {n : ℕ}

theorem GlobalTheory.ToricDistribution.mem_hatO_of_cong (hn : 0 < n) (hc : (n : OF E) ∈ c) {z : Af E}
    (hz : ∀ P, Valued.v (z P - 1) ≤ Valued.v (n : P.adicCompletion E)) : z ∈ hatO c := by sorry
