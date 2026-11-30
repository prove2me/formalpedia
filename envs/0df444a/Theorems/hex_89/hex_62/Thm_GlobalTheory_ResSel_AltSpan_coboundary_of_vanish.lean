-- Prove2me | Theorems.hex_89.hex_62.Thm_GlobalTheory_ResSel_AltSpan_coboundary_of_vanish
-- name    : GlobalTheory.ResSel.AltSpan.coboundary_of_vanish
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:36:18.949668+00:00
-- url     : https://prove2.me/theorems/8962e425-13d3-5ebc-a353-d3b052cea4b3
-- title:
--   Alt Span: coboundary of vanish
-- statement:
--   The Alt Span construction uses the coboundary of vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanTwoOfGaloisHypothesis.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanTwoOfGaloisHypothesis.lean#L17-L30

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

theorem GlobalTheory.ResSel.AltSpan.coboundary_of_vanish (L : Subgroup G) (hL : ∀ h ∈ L, T h = 1) (z : G) (d : K) (hd : d ≠ 1)
    (hz : T z = d • (1 : Matrix (Fin r) (Fin r) K)) (hc : ∀ g, g * z * g⁻¹ * z⁻¹ ∈ L) (f : G → Fin r → K)
    (hf : ∀ g h, f (g * h) = f g + T g *ᵥ f h) (h0 : ∀ h ∈ L, f h = 0) : ∃ m, ∀ g, f g = T g *ᵥ m - m := by sorry
