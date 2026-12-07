-- Prove2me | Theorems.hex_d8.hex_3b.Thm_GlobalTheory_FiltLevi_vanish_up
-- name    : GlobalTheory.FiltLevi.vanish_up
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:33:31.072617+00:00
-- url     : https://prove2.me/theorems/d83bc7df-3809-5a77-902e-894714cf3707
-- title:
--   Filt Levi: vanish up
-- statement:
--   The Filt Levi construction uses the vanish up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationCentralCharDistinct.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationCentralCharDistinct.lean#L31-L47

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_35.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharDistinct
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiltLevi
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G Y}

theorem GlobalTheory.FiltLevi.vanish_up (N : ℕ) (S : Fin (N + 1) → Subrepresentation ρ) (f : V →ₗ[ℂ] Y)
    (hf : ∀ g v, f (ρ g v) = τ g (f v)) (a b : ℕ)
    (hsep : ∀ t : Fin N, a ≤ t.val → t.val < b →
      ∃ (z : G) (c c' : ℂ), c ≠ c' ∧ (∀ y, τ z y = c • y) ∧ ∀ y, subQuot (S t.succ) (S t.castSucc) z y = c' • y)
    (h0 : ∀ i : Fin (N + 1), i.val = a → ∀ v ∈ (S i).toSubmodule, f v = 0) :
    ∀ n : ℕ, ∀ i : Fin (N + 1), i.val = a + n → i.val ≤ b → ∀ v ∈ (S i).toSubmodule, f v = 0 := by sorry
