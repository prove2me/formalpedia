-- Prove2me | Theorems.hex_99.hex_82.Thm_GlobalTheory_ResSel_AltSpan_cocycle_conj
-- name    : GlobalTheory.ResSel.AltSpan.cocycle_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:36:00.783566+00:00
-- url     : https://prove2.me/theorems/9982a8e6-0e3f-5428-8234-89316fa8b387
-- title:
--   Alt Span: cocycle conj
-- statement:
--   The Alt Span construction uses the cocycle conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanTwoOfGaloisHypothesis.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanTwoOfGaloisHypothesis.lean#L32-L40

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanTwoOfGaloisHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.AltSpan
variable {G K : Type} [Group G] [Field K] {r : ℕ} (T : G →* Matrix (Fin r) (Fin r) K)

theorem GlobalTheory.ResSel.AltSpan.cocycle_conj (f : G → Fin r → K) (hf : ∀ g h, f (g * h) = f g + T g *ᵥ f h) (g h : G) (hh : T h = 1) :
    f (g * h * g⁻¹) = T g *ᵥ f h := by sorry
