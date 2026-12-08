-- Prove2me | Theorems.hex_97.hex_34.Thm_GlobalTheory_HeckeSplitGen_FinF_isSplitIdem_of_delta
-- name    : GlobalTheory.HeckeSplitGen.FinF.isSplitIdem_of_delta
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T22:09:00.383909+00:00
-- url     : https://prove2.me/theorems/9734cd50-d959-5ed4-ad09-c297273376ff
-- title:
--   Fin F: is Split Idem of delta
-- statement:
--   The Fin F construction uses the is Split Idem of delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinPartEqOneMulInvMemSplitCongruenceIdeles.lean#L26-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinPartEqOneMulInvMemSplitCongruenceIdeles.lean#L26-L46

import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
import Definitions.hex_24.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartEqOneMulInvMemSplitCongruenceIdeles
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a8.hex_bd.Thm_GlobalTheory_HeckeSplitAll_Fin_isSplitIdem_of_delta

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

theorem GlobalTheory.HeckeSplitGen.FinF.isSplitIdem_of_delta (hσ : IsCMExt F E σ) (hΦ : Comp Φ) {P : HeightOneSpectrum (𝓞 E)}
    (hc : cP hσ P ≠ P) {e : AE F E} (he : IsDelta Φ P e) : IsSplitIdem σ e := by sorry
