-- Prove2me | Theorems.hex_6d.hex_de.Thm_GlobalTheory_CompanionTheory_RestT_pr_union_apply
-- name    : GlobalTheory.CompanionTheory.RestT.pr_union_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:24:28.348234+00:00
-- url     : https://prove2.me/theorems/6ddee3fd-12ca-5061-b84b-f8930899ec29
-- title:
--   Rest T: pr union apply
-- statement:
--   The Rest T construction uses the pr union apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L157-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L157-L166

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RestT
variable {ι G H : Type} {Γ Hs : ι → Type} [Group G] [∀ i, Group (Γ i)] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [∀ i, NormedAddCommGroup (Hs i)] [∀ i, InnerProductSpace ℂ (Hs i)]
  {a : ∀ i, Hs i → (H →L[ℂ] H)} {ξ : ∀ i, Hs i} {w : H}
variable (hc : ∀ i j, i ≠ j → ∀ y y', Commute (a i y) (a j y'))

theorem GlobalTheory.CompanionTheory.RestT.pr_union_apply [DecidableEq ι] (hw : ∀ i, a i (ξ i) w = w) (t u : Finset ι) {y : ∀ i, Hs i}
    (hy : ∀ i ∈ u, i ∉ t → y i = ξ i) : pr hc (t ∪ u) y w = pr hc t y w := by sorry
