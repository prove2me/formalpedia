-- Prove2me | Theorems.hex_72.hex_e5.Thm_GlobalTheory_redGL_single_mem
-- name    : GlobalTheory.redGL_single_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:22:29.75481+00:00
-- url     : https://prove2.me/theorems/72e572e0-4e3f-534a-9021-230b71926b90
-- title:
--   Global Theory: red GL single mem
-- statement:
--   The Global Theory construction uses the red GL single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGlReductionModPrime.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGlReductionModPrime.lean#L29-L32

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ff.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {n : ℕ}

theorem GlobalTheory.redGL_single_mem (P : HeightOneSpectrum (𝓞 E)) (j : Fin n) :
    (Pi.single j 1 : Sp E n) ∈ stdAt E n P := by sorry
