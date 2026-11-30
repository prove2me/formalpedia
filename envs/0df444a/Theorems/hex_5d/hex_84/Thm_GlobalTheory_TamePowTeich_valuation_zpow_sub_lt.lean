-- Prove2me | Theorems.hex_5d.hex_84.Thm_GlobalTheory_TamePowTeich_valuation_zpow_sub_lt
-- name    : GlobalTheory.TamePowTeich.valuation_zpow_sub_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:00:07.318619+00:00
-- url     : https://prove2.me/theorems/5d84f406-1d6e-5cdb-ba00-b3f90fbcc5f2
-- title:
--   Tame Pow Teich: valuation zpow sub lt
-- statement:
--   The Tame Pow Teich construction uses the valuation zpow sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsZetaPowCloseToUnitZpow.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsZetaPowCloseToUnitZpow.lean#L23-L36

import Mathlib
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsZetaPowCloseToUnitZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TamePowTeich
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.TamePowTeich.valuation_zpow_sub_lt (A : ValuationSubring Ω) {x y : Ω} (hx : A.valuation x = 1) (hy : A.valuation y = 1)
    (hxy : A.valuation (x - y) < 1) (e : ℤ) : A.valuation (x ^ e - y ^ e) < 1 := by sorry
