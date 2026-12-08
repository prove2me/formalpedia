-- Prove2me | Theorems.hex_98.hex_32.Thm_GlobalTheory_HeckeSplitGen_FinF_ev_sub
-- name    : GlobalTheory.HeckeSplitGen.FinF.ev_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T22:07:51.128568+00:00
-- url     : https://prove2.me/theorems/983253e4-efda-5149-83d2-d646ae0dfa9a
-- title:
--   Fin F: ev sub
-- statement:
--   The Fin F construction uses the ev sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinPartEqOneMulInvMemSplitCongruenceIdeles.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinPartEqOneMulInvMemSplitCongruenceIdeles.lean#L18-L19

import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
import Definitions.hex_24.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartEqOneMulInvMemSplitCongruenceIdeles
import Theorems.hex_50.hex_41.Thm_GlobalTheory_HeckeSplitAll_Fin_ev_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitGen GlobalTheory.HeckeSplitGen.FinF
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.CMPrimeIdele
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {Φ : AE F E →+* FiniteAdeleRing (𝓞 E) E}

theorem GlobalTheory.HeckeSplitGen.FinF.ev_sub (a b : AE F E) (Q : HeightOneSpectrum (𝓞 E)) : Φ (a - b) Q = Φ a Q - Φ b Q := by sorry
