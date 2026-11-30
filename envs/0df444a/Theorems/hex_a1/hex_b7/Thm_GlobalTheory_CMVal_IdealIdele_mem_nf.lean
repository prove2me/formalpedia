-- Prove2me | Theorems.hex_a1.hex_b7.Thm_GlobalTheory_CMVal_IdealIdele_mem_nf
-- name    : GlobalTheory.CMVal.IdealIdele.mem_nf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:36:23.998145+00:00
-- url     : https://prove2.me/theorems/a1b74e0d-d7b9-53b1-95a0-6bd4ddc1fec5
-- title:
--   Ideal Idele: mem nf
-- statement:
--   The Ideal Idele construction uses the mem nf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformiserIdeleMultiplicativeOnIdeals.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformiserIdeleMultiplicativeOnIdeals.lean#L80-L82

import Mathlib
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_e5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdeals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.IdealIdele
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CMVal.IdealIdele.mem_nf {w : HeightOneSpectrum (𝓞 E)} {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) (h : w.asIdeal ∣ I) :
    w.asIdeal ∈ normalizedFactors I := by sorry
