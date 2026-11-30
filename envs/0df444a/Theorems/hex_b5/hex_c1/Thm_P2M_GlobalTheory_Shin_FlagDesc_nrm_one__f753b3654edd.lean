-- Prove2me | Theorems.hex_b5.hex_c1.Thm_P2M_GlobalTheory_Shin_FlagDesc_nrm_one__f753b3654edd
-- name    : P2M_GlobalTheory_Shin_FlagDesc_nrm_one__f753b3654edd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:13:38.636116+00:00
-- url     : https://prove2.me/theorems/b5c18380-785a-5ac3-acc5-ebf3f5dde62a
-- title:
--   P2 M Global Theory Shin Flag Desc nrm one  f753b3654edd: P2 M Global Theory Shin Flag Desc nrm one  f753b3654edd
-- statement:
--   The P2 M Global Theory Shin Flag Desc nrm one  f753b3654edd construction uses the P2 M Global Theory Shin Flag Desc nrm one  f753b3654edd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUpperTwistedConjIffDefinedOverBase.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUpperTwistedConjIffDefinedOverBase.lean#L104-L109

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
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

theorem P2M_GlobalTheory_Shin_FlagDesc_nrm_one__f753b3654edd (s : F' ≃ₐ[F] F') (n : ℕ) : nrm s (1 : GL (Fin n) F') = 1 := by sorry

alias «GlobalTheory».«Shin».«FlagDesc».«nrm_one'» := P2M_GlobalTheory_Shin_FlagDesc_nrm_one__f753b3654edd
