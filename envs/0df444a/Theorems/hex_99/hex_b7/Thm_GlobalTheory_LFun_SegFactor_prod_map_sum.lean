-- Prove2me | Theorems.hex_99.hex_b7.Thm_GlobalTheory_LFun_SegFactor_prod_map_sum
-- name    : GlobalTheory.LFun.SegFactor.prod_map_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:20:09.460392+00:00
-- url     : https://prove2.me/theorems/99b753d8-e383-59f0-88d0-0c9239c8fadf
-- title:
--   Seg Factor: prod map sum
-- statement:
--   The Seg Factor construction uses the prod map sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SegmentsBoundsAndDoublingLFactor.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SegmentsBoundsAndDoublingLFactor.lean#L12-L18

import Mathlib
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_d6.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SegmentsBoundsAndDoublingLFactor
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.SegFactor
open GlobalTheory.LFun

theorem GlobalTheory.LFun.SegFactor.prod_map_sum {ι : Type} (s : Finset ι) (m : ι → Multiset ℂˣ) (F : ℂˣ → ℂ) :
    ((∑ i ∈ s, m i).map F).prod = ∏ i ∈ s, ((m i).map F).prod := by sorry
