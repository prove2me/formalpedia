-- Prove2me | Theorems.hex_4d.hex_ce.Thm_UpperTheory_V_AlgebraTools_Det_signLemma
-- name    : UpperTheory.V.AlgebraTools.Det.signLemma
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:13.977729+00:00
-- url     : https://prove2.me/theorems/4dce9fa7-b946-45ca-970a-2fe55807dc78
-- title:
--   Det: sign Lemma
-- statement:
--   The Det construction uses the sign Lemma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DeterminantRepresentations/SignLemma.lean#L6-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DeterminantRepresentations/SignLemma.lean#L6-L59

import Mathlib
import Definitions.hex_a2.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_SchurLine
import Definitions.hex_0a.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_SignLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix

theorem UpperTheory.V.AlgebraTools.Det.signLemma :
    ∀ {K G ι : Type} [Field K] [Group G] [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι K) (σ : G →* G) (μ : G → K)
    (B : Matrix ι ι K), Submodule.span K (Set.range ρ) = ⊤ → (∀ s, σ (σ s) = s) → (∀ s, μ (σ s) = μ s) → IsUnit B →
    (∀ s, (ρ s)ᵀ * B * ρ (σ s) = μ s • B) → Bᵀ = B ∨ Bᵀ = -B := by sorry
