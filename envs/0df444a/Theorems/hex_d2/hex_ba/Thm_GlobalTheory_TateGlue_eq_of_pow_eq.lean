-- Prove2me | Theorems.hex_d2.hex_ba.Thm_GlobalTheory_TateGlue_eq_of_pow_eq
-- name    : GlobalTheory.TateGlue.eq_of_pow_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:03:15.991671+00:00
-- url     : https://prove2.me/theorems/d2ba4b54-c63e-5788-8541-438156f84d52
-- title:
--   Tate Glue: eq of pow eq
-- statement:
--   The Tate Glue construction uses the eq of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordsOfGenericPoint.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordsOfGenericPoint.lean#L12-L16

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsOfGenericPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.TateGlue

theorem GlobalTheory.TateGlue.eq_of_pow_eq {G : Type} [CommGroup G] {N P : ℕ} (h : N.Coprime P) {a b : G}
    (h1 : a ^ N = b ^ N) (h2 : a ^ P = b ^ P) : a = b := by sorry
