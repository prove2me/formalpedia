-- Prove2me | Theorems.hex_bd.hex_29.Thm_Formalism_L2_Col_ciWeilChars_ok
-- name    : Formalism.L2.Col.ciWeilChars_ok
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:22:33.767501+00:00
-- url     : https://prove2.me/theorems/bd29d41b-7fd6-5068-a6b9-81fd5f39152f
-- title:
--   Col: ci Weil Chars ok
-- statement:
--   The Col construction uses the ci Weil Chars ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1630-L1650
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1630-L1650

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
variable {R : Ranks} (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.ciWeilChars_ok {m : ℕ} (hPr : Pr.Ok) {Ch : Chars X Pr m} (hCh : Ch.Ok) (σ₀ : X.K →+* ℂ) (ζ : {w // w ∈ Pr.vGs} → X.K)
    (hζ : ∀ w, ζ w ^ qOf w.1 = 1) (hσ : ∀ w, σ₀ (ζ w) = Complex.exp (2 * Real.pi * Complex.I / (qOf w.1 : ℂ))) {xi0 : X.E}
    (hxi : ciXiUnitG Pr xi0) : (ciWeilChars hPr Ch ζ hζ xi0).Ok := by sorry
