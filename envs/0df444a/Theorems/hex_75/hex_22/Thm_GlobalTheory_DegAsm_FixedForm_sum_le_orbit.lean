-- Prove2me | Theorems.hex_75.hex_22.Thm_GlobalTheory_DegAsm_FixedForm_sum_le_orbit
-- name    : GlobalTheory.DegAsm.FixedForm.sum_le_orbit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:45:02.296404+00:00
-- url     : https://prove2.me/theorems/75222716-2d96-5083-9aab-3dd81da0191b
-- title:
--   Fixed Form: sum le orbit
-- statement:
--   The Fixed Form construction uses the sum le orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumWeightsInequivalentHermFrameTermsLe.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumWeightsInequivalentHermFrameTermsLe.lean#L15-L34

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_29.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFrameWeightSumSameDatumLeStatement
import Definitions.hex_d0.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardInnerLatticesWithDefiniteTraceLeNormStatement
import Definitions.hex_c7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonUnipotentStabiliserPreservesTermsAndDatum
import Definitions.hex_30.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolPos
import Definitions.hex_9d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumWeightsInequivalentHermFrameTermsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm GlobalTheory.DegAsm.FixedForm

theorem GlobalTheory.DegAsm.FixedForm.sum_le_orbit {G α ι : Type} [Group G] [MulAction G α] (Q : α → Prop) (w : α → ℝ≥0∞)
    (t : Finset ι) (x : ι → α) (hQ : ∀ i ∈ t, ∀ ρ : G, Q (ρ • x i) ∧ w (ρ • x i) = w (x i))
    (hd : ∀ i ∈ t, ∀ i' ∈ t, (∃ ρ : G, ρ • x i = x i') → i = i') :
    ∑ i ∈ t, w (x i) ≤ ∑' o : MulAction.orbitRel.Quotient G α, if Q o.out then w o.out else 0 := by sorry
