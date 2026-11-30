-- Prove2me | Theorems.hex_95.hex_d1.Thm_Formalism_MainNotions_J_ne_bot_of_rank_pos
-- name    : Formalism.MainNotions.J.ne_bot_of_rank_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:07:23.384612+00:00
-- url     : https://prove2.me/theorems/95d13b6c-8147-52ee-bf00-2d04a0bf9000
-- title:
--   J: ne bot of rank pos
-- statement:
--   The J construction uses the ne bot of rank pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L682-L692
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L682-L692

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.J.ne_bot_of_rank_pos {K : Type} [Field K] [NumberField K] [StarRing K] (A : HLat K)
    (h : 0 < A.rank) : A.L ≠ ⊥ := by sorry
