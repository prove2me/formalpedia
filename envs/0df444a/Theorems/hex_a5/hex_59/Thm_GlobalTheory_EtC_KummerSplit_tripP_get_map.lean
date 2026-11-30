-- Prove2me | Theorems.hex_a5.hex_59.Thm_GlobalTheory_EtC_KummerSplit_tripP_get_map
-- name    : GlobalTheory.EtC.KummerSplit.tripP.get_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:17:28.872166+00:00
-- url     : https://prove2.me/theorems/a559b7e7-f7ad-57f4-9d7f-2dbef7990ae4
-- title:
--   trip P: get map
-- statement:
--   The trip P construction uses the get map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecEqZeroOfLoc.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecEqZeroOfLoc.lean#L52-L53

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecEqZeroOfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KummerSplit

theorem GlobalTheory.EtC.KummerSplit.tripP.get_map {q : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (x : (tripP q).obj (op U)) :
    tripP.get ((tripP q).map g.op x) = (tripP.get x).map g.appTop.hom := by sorry
