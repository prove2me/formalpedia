-- Prove2me | Theorems.hex_54.hex_b6.Thm_GlobalTheory_LFun_norm_le_card_of_heckeVec_eq_smul
-- name    : GlobalTheory.LFun.norm_le_card_of_heckeVec_eq_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:22:13.123253+00:00
-- url     : https://prove2.me/theorems/54b6e27b-d439-57cd-9b70-e8911855a0a0
-- title:
--   LFun: norm le card of hecke Vec eq smul
-- statement:
--   The LFun construction uses the norm le card of hecke Vec eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormHeckeEigenvalueLeCardCosets.lean#L6-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormHeckeEigenvalueLeCardCosets.lean#L6-L63

import Mathlib
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_78.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormHeckeEigenvalueLeCardCosets
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LFun

theorem GlobalTheory.LFun.norm_le_card_of_heckeVec_eq_smul :
    ∀ (G : Type) [Group G] (K : Subgroup G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
      (Bf : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ), (∀ x y, Bf y x = starRingEnd ℂ (Bf x y)) → (∀ x, x ≠ 0 → 0 < (Bf x x).re) →
      (∀ g x y, Bf (ρ g x) (ρ g y) = Bf x y) → ∀ (h : G → ℂ) (x : V) (c : ℂ), (∀ g, ‖h g‖ ≤ 1) →
      {q : G ⧸ K | h q.out ≠ 0}.Finite → x ≠ 0 → GlobalTheory.LFun.heckeVec ρ K h x = c • x →
      ‖c‖ ≤ Nat.card {q : G ⧸ K // h q.out ≠ 0} := by sorry
