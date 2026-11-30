-- Prove2me | Theorems.hex_4b.hex_59.Thm_GlobalTheory_UnipFlagCore_cocompact_of_mem_iff_adelic
-- name    : GlobalTheory.UnipFlagCore.cocompact_of_mem_iff_adelic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:13:55.708885+00:00
-- url     : https://prove2.me/theorems/4b596975-a27c-51f3-b656-40ba84192428
-- title:
--   Unip Flag Core: cocompact of mem iff adelic
-- statement:
--   The Unip Flag Core construction uses the cocompact of mem iff adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L766-L774
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L766-L774

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_AutFunCompare_inclA_injective
import Theorems.hex_f9.hex_59.Thm_GlobalTheory_AutFunCompare_tens_cocompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.UnipFlagCore
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.AutFunCompare (tens_cocompact inclA_injective)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J)
include hσ hJ

theorem GlobalTheory.UnipFlagCore.cocompact_of_mem_iff_adelic {r : ℕ} (e : Fin r → Fin n → E) (he : LinearIndependent E e)
    (h0 : ∀ a b, hE σ J (e a) (e b) = 0) (N : Subgroup (HA (AF F) σ J))
    (hN : ∀ g, g ∈ N ↔
      (∀ a, ∃ c : Fin r → AF F ⊗[F] E, (∀ b, a ≤ b → c b = 0) ∧
        ((HA.mat _ σ J g).1 - 1) *ᵥ ratTup (F := F) (AF F) e a = ∑ b, c b • ratTup (F := F) (AF F) e b) ∧
      ∀ x : Fin n → AF F ⊗[F] E, (∀ a, hR (AF F) σ J (ratTup (F := F) (AF F) e a) x = 0) → ∃ c : Fin r → AF F ⊗[F] E,
        ((HA.mat _ σ J g).1 - 1) *ᵥ x = ∑ b, c b • ratTup (F := F) (AF F) e b) :
    ∃ K : Set N, IsCompact K ∧ ∀ m : N, ∃ γ : N, HA.mat _ σ J γ.1 ∈ HFin (AF F) σ J ∧ ∃ k ∈ K, m = γ * k := by sorry
