-- Prove2me | Theorems.hex_c0.hex_59.Thm_PositivityTheory_Xgp_c_bm_exists_period_exists_periodMatrix
-- name    : PositivityTheory.Xgp.c_bm_exists_period.exists_periodMatrix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:25:59.752492+00:00
-- url     : https://prove2.me/theorems/c059f190-0bec-571c-b46a-cc5e68e78ed0
-- title:
--   c bm exists period: exists period Matrix
-- statement:
--   The c bm exists period construction uses the exists period Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsPeriodMatrix.lean#L98-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsPeriodMatrix.lean#L98-L270

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_f6.hex_26.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_PeriodGramConj
import Definitions.hex_6c.hex_f7.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenDet
import Definitions.hex_7c.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPeriodMatrix
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period

theorem PositivityTheory.Xgp.c_bm_exists_period.exists_periodMatrix {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {p q : ℕ} {B : Set X} (hB : IsOpen B)
    {u₀ : X} (hu₀ : u₀ ∈ B) {A : X → Matrix (Fin p) (Fin q ⊕ Fin p) ℂ} {Bm : X → Matrix (Fin q) (Fin q ⊕ Fin p) ℂ}
    (hA : HolM B A) (hBm : HolM B Bm) {Go : X → Matrix (Fin q) (Fin q) ℂ} {Gw : X → Matrix (Fin p) (Fin p) ℂ}
    (hGo : ∀ u ∈ B, (Go u).PosDef) (hGw : ∀ u ∈ B, (Gw u).PosDef) {Ψ : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℂ}
    (hΨ : ∀ u ∈ B, Ψ = (A u)ᴴ * Gw u * A u - ((Bm u)ᴴ * Go u * Bm u)ᵀ)
    (hM : (fromRows ((Bm u₀).map (starRingEnd ℂ)) (A u₀)).det ≠ 0) :
    ∃ (B' : Set X) (Pi : X → Matrix (Fin (p + q)) (Fin (p + q)) ℂ), IsOpen B' ∧ u₀ ∈ B' ∧ B' ⊆ B ∧ HolM B' Pi ∧
      (∀ u ∈ B', IsPeriodGram p (Pi u)
        ((fromBlocks (Go u)ᵀ⁻¹ 0 0 (Gw u)).submatrix (blockEquiv p q).symm (blockEquiv p q).symm)) ∧
      ∀ v : X, (∀ a b : Fin (p + q), p + q - p ≤ (a : ℕ) → (b : ℕ) < p + q - p → ((Pi u₀)⁻¹ * dM Pi u₀ v) a b = 0) →
        ∀ (α : Matrix (Fin p) (Fin p) ℂ) (β : Matrix (Fin p) (Fin q) ℂ),
          dM A u₀ v = α * A u₀ + β * (Bm u₀).map (starRingEnd ℂ) → β = 0 := by sorry
