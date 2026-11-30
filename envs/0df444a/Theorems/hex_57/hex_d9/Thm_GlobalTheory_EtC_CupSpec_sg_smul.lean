-- Prove2me | Theorems.hex_57.hex_d9.Thm_GlobalTheory_EtC_CupSpec_sg_smul
-- name    : GlobalTheory.EtC.CupSpec.sg_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:12.679559+00:00
-- url     : https://prove2.me/theorems/57d94bbc-aae0-570f-9047-827954226ffa
-- title:
--   Cup Spec: sg smul
-- statement:
--   The Cup Spec construction uses the sg smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L103-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L103-L103

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.CupSpec.sg_smul {A : Type*} [AddCommGroup A] (j : ℤ) (a : A) : j.negOnePow • a = sg j • a := by sorry
