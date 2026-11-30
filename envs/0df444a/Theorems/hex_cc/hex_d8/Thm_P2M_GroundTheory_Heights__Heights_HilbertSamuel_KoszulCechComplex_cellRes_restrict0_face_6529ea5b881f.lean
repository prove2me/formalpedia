-- Prove2me | Theorems.hex_cc.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_restrict0_face_6529ea5b881f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_restrict0_face_6529ea5b881f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:03:29.301756+00:00
-- url     : https://prove2.me/theorems/ccd8cc91-332c-545f-9086-3aa9341658b0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cell Res restrict0 face 6529ea5b881f: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cell Res restrict0 f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cell Res restrict0 face 6529ea5b881f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cell Res restrict0 face 6529ea5b881f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L200-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L200-L215

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_restrict0_face_6529ea5b881f {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] {z : KH.CechC S ι M 0}
    (hz : KH.cechD S ι M 0 z = 0) {n : ℕ} (I : KH.Cell K ι (n + 1)) (k : K) (i : ι k)
    (h : (∀ l, (Function.update I.1 k ((I.1 k).erase i) l).Nonempty) ∧
      ∑ l, ((Function.update I.1 k ((I.1 k).erase i) l).card - 1) = n) :
    KH.cellRes S M (Function.update I.1 k ((I.1 k).erase i)) I.1 (restrict0 z (⟨_, h⟩ : KH.Cell K ι n)) =
      restrict0 z I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechComplex».«cellRes_restrict0_face» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_restrict0_face_6529ea5b881f
