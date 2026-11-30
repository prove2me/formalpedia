-- Prove2me | Theorems.hex_a0.hex_9f.Thm_GlobalTheory_InverseHalfDifferent_exists_single_mem_span
-- name    : GlobalTheory.InverseHalfDifferent.exists_single_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:10:08.911391+00:00
-- url     : https://prove2.me/theorems/a09ff47b-bdf8-5f79-850d-c2b5f4495c15
-- title:
--   Inverse Half Different: exists single mem span
-- statement:
--   The Inverse Half Different construction uses the exists single mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegersMemInverseHalfDifferent.lean#L11-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegersMemInverseHalfDifferent.lean#L11-L56

import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegersMemInverseHalfDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.InverseHalfDifferent

theorem GlobalTheory.InverseHalfDifferent.exists_single_mem_span {E M ι : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    [Finite ι] [DecidableEq ι] (f : ι → E →+* M) (hf : Function.Injective f) (i : ι) :
    ∃ s : M, s ≠ 0 ∧ (Pi.single i s : ι → M) ∈
      Submodule.span (𝓞 M) (Set.range fun a : 𝓞 E => fun j => f j (a : E)) := by sorry
