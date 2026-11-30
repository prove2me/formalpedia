-- Prove2me | Theorems.hex_c3.hex_80.Thm_GlobalTheory_MayerVietorisEqv_a4
-- name    : GlobalTheory.MayerVietorisEqv.a4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:02:43.81598+00:00
-- url     : https://prove2.me/theorems/c38028c0-2327-5721-af51-f14035fcfb18
-- title:
--   Mayer Vietoris Eqv: a4
-- statement:
--   The Mayer Vietoris Eqv construction uses the a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MayerVietorisEquivalenceOfCover.lean#L9-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MayerVietorisEquivalenceOfCover.lean#L9-L63

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExactStatement
import Definitions.hex_d9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MayerVietorisEquivalenceOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.MayerVietorisEqv

theorem GlobalTheory.MayerVietorisEqv.a4 : GlobalTheory.EtC.A4 := by sorry
