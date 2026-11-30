-- Prove2me | Theorems.hex_6d.hex_e1.Thm_GlobalTheory_LKTorus_KerOne_fixOfK_apply
-- name    : GlobalTheory.LKTorus.KerOne.fixOfK_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:25.614039+00:00
-- url     : https://prove2.me/theorems/6de1b520-5ddf-50fd-9c59-0506caa9dba0
-- title:
--   Ker One: fix Of K apply
-- statement:
--   The Ker One construction uses the fix Of K apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromKSurjective.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromKSurjective.lean#L24-L25

import Mathlib
import Definitions.hex_de.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemShaKernelIffLocallyTrivial
import Definitions.hex_e9.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsingletonComplex
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromKSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.LKTorus GlobalTheory.LKTorus.KerOne
variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L]

theorem GlobalTheory.LKTorus.KerOne.fixOfK_apply (c : L →ₐ[ℚ] L) (hcK : ∀ x : K, c (algebraMap K L x) = algebraMap K L x) (a : Kˣ) :
    (((fixOfK c hcK a : fixU ℚ c) : Lˣ) : L) = algebraMap K L a := by sorry

attribute [defeq] GlobalTheory.LKTorus.KerOne.fixOfK_apply
