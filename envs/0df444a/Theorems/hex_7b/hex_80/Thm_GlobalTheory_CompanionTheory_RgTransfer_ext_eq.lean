-- Prove2me | Theorems.hex_7b.hex_80.Thm_GlobalTheory_CompanionTheory_RgTransfer_ext_eq
-- name    : GlobalTheory.CompanionTheory.RgTransfer.ext_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:29:54.681197+00:00
-- url     : https://prove2.me/theorems/7b807d9c-b54f-40ed-888e-31f79242fa3c
-- title:
--   Rg Transfer: ext eq
-- statement:
--   The Rg Transfer construction uses the ext eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CorrESymmCoe.lean#L170-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CorrESymmCoe.lean#L170-L197

import Mathlib
import Definitions.hex_89.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_StripEntire
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransfer
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {G' : Type} [Group G'] [TopologicalSpace G']
variable {Γ K Q : Subgroup G} {Γ' K' : Subgroup G'} {π : Q →* G'} {ι : G' →* Q} {c₀ : G → ℂ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.CompanionTheory.RgTransfer.ext_eq (hL : IsLevi Γ K Q Γ' K' π ι c₀) (ρ : K →* (W →L[ℂ] W))
    {F : G' → E →L[ℂ] fixSp K Q π c₀ ρ} (hF : Equi hL ρ F) (q : Q) (k : K) :
    ext hL ρ F ((q : G) * k) = (am ρ c₀ π q k).comp (F (π q)) := by sorry
