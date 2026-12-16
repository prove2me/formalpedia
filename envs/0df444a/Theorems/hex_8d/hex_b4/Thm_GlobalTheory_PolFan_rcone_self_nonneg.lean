-- Prove2me | Theorems.hex_8d.hex_b4.Thm_GlobalTheory_PolFan_rcone_self_nonneg
-- name    : GlobalTheory.PolFan.rcone_self_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:13:38.788037+00:00
-- url     : https://prove2.me/theorems/8db46601-c7aa-5f19-80ae-884eacc6564e
-- title:
--   Pol Fan: rcone self nonneg
-- statement:
--   The Pol Fan construction uses the rcone self nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemStarDepthSetThroughRadicalFreePresentation.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemStarDepthSetThroughRadicalFreePresentation.lean#L85-L89

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan
variable {X : Type} [AddCommGroup X] {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}

theorem GlobalTheory.PolFan.rcone_self_nonneg (hn : ∀ i y, 0 ≤ γ i y y) {G : X →ₗ[ℤ] X →ₗ[ℤ] ℝ} (hG : G ∈ rcone γ) (y : X) :
    0 ≤ G y y := by sorry
