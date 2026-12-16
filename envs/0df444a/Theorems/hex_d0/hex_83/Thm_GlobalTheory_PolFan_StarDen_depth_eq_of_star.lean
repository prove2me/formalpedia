-- Prove2me | Theorems.hex_d0.hex_83.Thm_GlobalTheory_PolFan_StarDen_depth_eq_of_star
-- name    : GlobalTheory.PolFan.StarDen.depth_eq_of_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:03:24.918998+00:00
-- url     : https://prove2.me/theorems/d083f640-bc84-54b3-8a70-2cd086ebf9ae
-- title:
--   Star Den: depth eq of star
-- statement:
--   The Star Den construction uses the depth eq of star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthCommonDenominatorRankLe.lean#L67-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthCommonDenominatorRankLe.lean#L67-L104

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPoint
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBound
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentreDepthLeStarDepthOfCellStatement
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_e9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinRepsProjectiveFinrankLeNumberField
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthCommonDenominatorRankLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarDen
variable {O : Type} [CommRing O] {bar : O → O} {ψ w : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X] {m : ℕ}

theorem GlobalTheory.PolFan.StarDen.depth_eq_of_star {γ : Fin m → LinearMap.BilinForm ℤ X} (hγ : IsCell bar ψ γ)
    {v : LinearMap.BilinForm ℤ X} (hvb : v ∈ balForms bar X) (hvp : ∀ y, 0 ≤ v y y) (hvw : w.evalZ v = 1)
    (hvc : InRCone γ v) (hv0 : v ≠ 0)
    (huniq : ∀ v' ∈ balForms bar X, (∀ y, 0 ≤ v' y y) → w.evalZ v' = 1 → InRCone γ v' → v' = v)
    {m' : ℕ} {s : Fin m' ↪ Fin m} {h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ} (hF : IsFaceCut γ s h) (hhv : 0 < h v)
    {β : LinearMap.BilinForm ℤ X} (hβ : toReal β ∈ rcone (Fin.cons v fun j => γ (s j))) :
    (h v : ℝ) * (starDepth bar ψ w).evalZ β = h β := by sorry
