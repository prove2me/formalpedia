-- Prove2me | Theorems.hex_67.hex_70.Thm_PositivityTheory_Xgp_c_bm_exists_hom_change_gen
-- name    : PositivityTheory.Xgp.c_bm_exists_hom.change_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:09:44.046307+00:00
-- url     : https://prove2.me/theorems/67707e96-70ad-53ec-8466-6cafe37b6a20
-- title:
--   c bm exists hom: change gen
-- statement:
--   The c bm exists hom construction uses the change gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsValueAtZpow.lean#L74-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsValueAtZpow.lean#L74-L91

import Mathlib
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_39.hex_58.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsValueAtZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_hom
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} (M : FlagModel y Ψ N j)

theorem PositivityTheory.Xgp.c_bm_exists_hom.change_gen {F F' : FrameData ι Ψ N M.Ω M.blk} (hF : M.IsFrame F) (hF' : M.IsFrame F') {p : Ψ × Fin N} {k : K}
    (hp : M.blk p = some k) (m : ι k) {I' : Finset (Fin N)} (hI : IsStepRows N j p.2 I') :
    detFac j p.2 ((F.T p.1)⁻¹ * F'.T p.1) * (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b p k') *
      ∑ I, F.u ⟨k, m⟩ I * minorIJ ((F.T p.1)⁻¹ * F'.T p.1) I I' =
      (∏ k', M.x ⟨k', F'.c k'⟩ ^ M.b p k') * F'.u ⟨k, m⟩ I' := by sorry
