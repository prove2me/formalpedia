-- Prove2me | Theorems.hex_ca.hex_7a.Thm_GlobalTheory_LoopC_Partner_pair_eq_zero
-- name    : GlobalTheory.LoopC.Partner.pair_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:54:07.617963+00:00
-- url     : https://prove2.me/theorems/ca7a1d24-3f87-59bb-95e4-f005c8fc2c57
-- title:
--   Partner: pair eq zero
-- statement:
--   The Partner construction uses the pair eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPartnerLift.lean#L49-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPartnerLift.lean#L49-L71

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
open Matrix
variable {E : Type} [Field E] {r : ℕ}

theorem GlobalTheory.LoopC.Partner.pair_eq_zero [StarRing E] (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (a b : Fin (r + 1) → E) (T T' : E)
    (hG : Z.det * star Z.det - T * T' * ((Z.submatrix Fin.castSucc Fin.castSucc).det *
      star (Z.submatrix Fin.castSucc Fin.castSucc).det) ≠ 0)
    (h1 : Z *ᵥ b = Pi.single (Fin.last r) (T * a (Fin.last r)))
    (h2 : Zᴴ *ᵥ a = Pi.single (Fin.last r) (T' * b (Fin.last r))) : a = 0 ∧ b = 0 := by sorry
