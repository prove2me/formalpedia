-- Prove2me | Theorems.hex_53.hex_a1.Thm_GlobalTheory_CompanionTheory_EisCore_eis_add_ht
-- name    : GlobalTheory.CompanionTheory.EisCore.eis_add_ht
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:03:06.671819+00:00
-- url     : https://prove2.me/theorems/53a12c94-277a-5f0c-85ad-b0f48c3b448e
-- title:
--   Eis Core: eis add ht
-- statement:
--   The Eis Core construction uses the eis add ht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrincipalIdentityAssembly.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrincipalIdentityAssembly.lean#L33-L39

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
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem GlobalTheory.CompanionTheory.EisCore.eis_add_ht {Γ K : Subgroup G} {l : G → ℝ} (hl : IsHt Γ K ⊤ l) (P : Subgroup G) (c : G → ℂ)
    (ρ : K →* (W →L[ℂ] W)) (Λ : G → ℂ) (g : G) (w : W) :
    eis Γ K P c ρ (fun x => (l x : ℂ) + Λ x) g w = Complex.exp (l g) • eis Γ K P c ρ Λ g w := by sorry
