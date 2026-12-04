-- Prove2me | Theorems.hex_80.hex_2e.Thm_GlobalTheory_ToricDistribution_mem_hatOUnits_of_cong
-- name    : GlobalTheory.ToricDistribution.mem_hatOUnits_of_cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:52:40.258833+00:00
-- url     : https://prove2.me/theorems/802e9136-83a4-5020-b3cd-107b420625f5
-- title:
--   Toric Distribution: mem hat OUnits of cong
-- statement:
--   The Toric Distribution construction uses the mem hat OUnits of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsHeckeLOfHasInf.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsHeckeLOfHasInf.lean#L49-L56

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

theorem GlobalTheory.ToricDistribution.mem_hatOUnits_of_cong (hn : 0 < n) (hc : (n : OF E) ∈ c) {u : (Af E)ˣ} (hu : Cong n u) : u ∈ hatOUnits c := by sorry
