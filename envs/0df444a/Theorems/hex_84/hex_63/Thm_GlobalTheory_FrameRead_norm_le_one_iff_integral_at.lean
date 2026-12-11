-- Prove2me | Theorems.hex_84.hex_63.Thm_GlobalTheory_FrameRead_norm_le_one_iff_integral_at
-- name    : GlobalTheory.FrameRead.norm_le_one_iff_integral_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:27:54.676963+00:00
-- url     : https://prove2.me/theorems/8463c886-b848-5eea-a10a-ea47b6d2c89e
-- title:
--   Frame Read: norm le one iff integral at
-- statement:
--   The Frame Read construction uses the norm le one iff integral at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeOneIffIntegralAtPadicEmbeddingPlace.lean#L18-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeOneIffIntegralAtPadicEmbeddingPlace.lean#L18-L41

import Mathlib
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_eb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneIffIntegralAtPadicEmbeddingPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrameRead

theorem GlobalTheory.FrameRead.norm_le_one_iff_integral_at : ∀ (K : Type) [Field K] [NumberField K] (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 K)) (e0 : K →+* PadicAlgCl l), AtPlace w e0 → ∀ x : K, ‖e0 x‖ ≤ 1 ↔ ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ ∃ r : 𝓞 K, (s : K) * x = r := by sorry
