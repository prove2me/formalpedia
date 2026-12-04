-- Prove2me | Theorems.hex_a9.hex_ca.Thm_GlobalTheory_FlagBundle_StepLift_existsUnique_bears
-- name    : GlobalTheory.FlagBundle.StepLift.existsUnique_bears
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:24:42.424483+00:00
-- url     : https://prove2.me/theorems/a9ca3221-51e1-546e-8707-517f7f9919a5
-- title:
--   Step Lift: exists Unique bears
-- statement:
--   The Step Lift construction uses the exists Unique bears property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniqueProjectiveBundleFlagRefinement.lean#L130-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniqueProjectiveBundleFlagRefinement.lean#L130-L237

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_98.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueProjectiveBundleFlagRefinement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.StepLift
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
variable {ι : Type} {m k k' : ι → ℕ} {τ : ι} {K : Type} [Field K]
variable {F : Type} [Field F] {Ω Ω' : Type} [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']

theorem GlobalTheory.FlagBundle.StepLift.existsUnique_bears (F Ω Ω' : Type) [Field F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
    (M : RatModel F Ω) (M' : RatModel F Ω') (φ : Ω →ₐ[F] Ω') (f : M'.Z ⟶ M.Z) (ι : Type) [Finite ι]
    (m k k' : ι → ℕ) (S : Fr M m k) (S' : Fr M' m k') (τ : ι) (hk : k τ < m τ) (A₀ : Mat m Ω)
    (EE : M.Lat (Rest m k τ)) (s : Rest m k τ → Ω') (h1 : k' τ = k τ + 1) (h2 : ∀ τ', τ' ≠ τ → k' τ' = k τ')
    (hA₀ : A₀ ∈ S.S (genericPoint M.Z))
    (hE : ∀ z, ∀ A ∈ S.S z, (dualBlock k τ A₀ A).det ≠ 0 ∧
      EE.E z = Submodule.span (M.O z) (Set.range (dualBlock k τ A₀ A)))
    (hP : ProjPoints M EE M' φ f s) (hS : ∀ z', S'.S z' = stepSet S τ hk A₀ M' φ f s z')
    (K : Type) [Field K] (x : Sp K ⟶ M.Z) (A : Mat m Ω) (hA : A ∈ S.S (x (IsLocalRing.closedPoint K)))
    (h : Mat m K) (hh : Par k ⊤ h) : ∃! p : Sp K ⟶ M'.Z, p ≫ f = x ∧ Bears S' φ A h p := by sorry
