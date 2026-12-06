-- Prove2me | Theorems.hex_5b.hex_e6.Thm_GlobalTheory_TorFin_isIntMod_of_neg_of_le
-- name    : GlobalTheory.TorFin.isIntMod_of_neg_of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:41:44.382649+00:00
-- url     : https://prove2.me/theorems/5be698fa-27fe-5df2-b1ae-5a76bce5407b
-- title:
--   Tor Fin: is Int Mod of neg of le
-- statement:
--   The Tor Fin construction uses the is Int Mod of neg of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModuleRankOneRight.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModuleRankOneRight.lean#L9-L25

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleRankOneLeftStatement
import Definitions.hex_c7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleRankOneRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open GlobalTheory GlobalTheory.TorFin

theorem GlobalTheory.TorFin.isIntMod_of_neg_of_le {A : Type} [Ring A] [Algebra ℂ A] {Z Z' : Subalgebra ℂ A} {I I' : Submodule ℂ A} {H : A}
    (hZ : Z' ≤ Z) (hI : I' ≤ I) (h : IsIntMod Z' I' (-H)) : IsIntMod Z I H := by sorry
