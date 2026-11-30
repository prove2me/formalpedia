-- Prove2me | Theorems.hex_71.hex_ec.Thm_GlobalTheory_CompanionTheory_EisCore_leftFam_of
-- name    : GlobalTheory.CompanionTheory.EisCore.leftFam_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:03:06.678326+00:00
-- url     : https://prove2.me/theorems/71ec7e2e-3a52-5ce3-9091-adf28a49529b
-- title:
--   Eis Core: left Fam of
-- statement:
--   The Eis Core construction uses the left Fam of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrincipalIdentityAssembly.lean#L99-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrincipalIdentityAssembly.lean#L99-L131

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_c6.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrincipalIdentityAssembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCore
variable {G : Type} [Group G] [TopologicalSpace G] {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EisCore.leftFam_of {T : Type} [TopologicalSpace T] {t : ℂ → T → ℂ} (x : IdeleGroup k) (A B : ℂ) {N : ℝ} (hN : 3 / 2 ≤ N)
    (h1 : ∀ κ, DifferentiableOn ℂ (fun s => t s κ) {s | 1 < s.re})
    (h2 : ContinuousOn (fun y : ℂ × T => t y.1 y.2) ({s | 1 < s.re} ×ˢ Set.univ))
    (h3 : ∀ a b : ℝ, 1 < a → ∃ M : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ∀ κ, ‖t s κ‖ ≤ M) :
    LeftFam fun z κ => -A * ((N : ℂ) - z) * B * modPow x ((N : ℂ) - z) * t ((N : ℂ) - z) κ := by sorry
