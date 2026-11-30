-- Prove2me | Theorems.hex_75.hex_87.Thm_GlobalTheory_Shin_FlagDesc_inPar_mul
-- name    : GlobalTheory.Shin.FlagDesc.inPar_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:19:42.425744+00:00
-- url     : https://prove2.me/theorems/75872728-39b8-51be-9f94-1415526062e6
-- title:
--   Flag Desc: in Par mul
-- statement:
--   The Flag Desc construction uses the in Par mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUpperTwistedConjIffDefinedOverBase.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUpperTwistedConjIffDefinedOverBase.lean#L33-L36

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_d0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLBasicPropertiesStatement
import Definitions.hex_27.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfNormOneInSubalgebraStatement
import Definitions.hex_37.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTwistedConjIffDefinedOverBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.FlagDesc

theorem GlobalTheory.Shin.FlagDesc.inPar_mul {K : Type} [Field K] {a n : ℕ} {x z : GL (Fin n) K} (hx : InPar a x) (hz : InPar a z) :
    InPar a (x * z) := by sorry
