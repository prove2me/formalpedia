-- Prove2me | Theorems.hex_aa.hex_04.Thm_UpperTheory_V_Af_CohB_toCo_apply
-- name    : UpperTheory.V.Af.CohB.toCo_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:34:47.280883+00:00
-- url     : https://prove2.me/theorems/aa04e847-1d96-598c-a14d-fc69eb16e665
-- title:
--   Coh B: to Co apply
-- statement:
--   The Coh B construction uses the to Co apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HomologyRank/RankHomology.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HomologyRank/RankHomology.lean#L59-L60

import Mathlib
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep CategoryTheory
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CohB
variable {Γ X Y I : Type} [Group Γ] [MulAction Γ X] [MulAction Γ Y]

theorem UpperTheory.V.Af.CohB.toCo_apply (p : X → Y) (hp : ∀ (γ : Γ) x, p (γ • x) = γ • p x) (y : Y) {d : ℕ} (ξ : Γ →* Matrix (Fin d) (Fin d) ℂ)
    (f : X → Fin d → ℂ) (g : Γ) (x : ↥(fib p hp y)) : (toCo p hp y ξ f).1 g x = ξ g *ᵥ f (g⁻¹ • x.1) := by sorry
