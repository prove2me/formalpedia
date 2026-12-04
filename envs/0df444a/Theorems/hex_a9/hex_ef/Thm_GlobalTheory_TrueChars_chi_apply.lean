-- Prove2me | Theorems.hex_a9.hex_ef.Thm_GlobalTheory_TrueChars_chi_apply
-- name    : GlobalTheory.TrueChars.chi_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:22:42.361432+00:00
-- url     : https://prove2.me/theorems/a9efd1a2-82c9-5466-91a1-6852993fc68c
-- title:
--   True Chars: chi apply
-- statement:
--   The True Chars construction uses the chi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalAdditiveCharApply.lean#L298-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalAdditiveCharApply.lean#L298-L303

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open Formalism.L2.Host (HChar atFin IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TrueChars
variable {X : Fields} {Pr : Primes X}
variable (hPr : Pr.Ok) {m : ℕ} (σ₀ : X.K →+* ℂ)
  (hr : ∀ (i : Fin 2) (z : ℂ), z ^ (Pr.g i * (Pr.g i - 1)) = 1 → ∃ y, σ₀ y = z)
  (om : ∀ i : Fin 2, (ZMod (Pr.g i))ˣ →* ℂˣ) (mu : Fin m → HChar X.E) (eta : HChar X.E) (xi0 : X.E)

theorem GlobalTheory.TrueChars.chi_apply (w : {w // w ∈ Pr.vGs}) {i : Fin 2} (hi : w.1 ∈ Pr.vG i) (j : Fin m)
    (c : (𝓞 X.E ⧸ w.1.asIdeal)ˣ) (a : (ZMod (Pr.g i))ˣ) (h : resEquiv hPr hi c = a) :
    (trueChars hPr σ₀ hr om mu eta xi0).chi j w c = omK σ₀ (hPr.g_prime i) (hr i) (om i) a ^ (2 * (j.1 + 1)) := by sorry
