-- Prove2me | Theorems.hex_c2.hex_d1.Thm_Formalism_L2_Col_ciJG_of_Cbe
-- name    : Formalism.L2.Col.ciJG_of_Cbe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:21:37.846682+00:00
-- url     : https://prove2.me/theorems/c2d1b63c-4912-543c-bab7-b24fafdb582a
-- title:
--   Col: ci JG of Cbe
-- statement:
--   The Col construction uses the ci JG of Cbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L894-L897
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L894-L897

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ciJG_of_Cbe {k₀ r0 t n c : ℕ} {r : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hr : r ∈ Loc.Cbe (LocE.JG P q k₀ r0 t n c) 1) :
    r ∈ LocE.JG P q k₀ r0 t n c := by sorry
