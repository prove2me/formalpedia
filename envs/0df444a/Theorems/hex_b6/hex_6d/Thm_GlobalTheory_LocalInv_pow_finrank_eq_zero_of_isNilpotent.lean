-- Prove2me | Theorems.hex_b6.hex_6d.Thm_GlobalTheory_LocalInv_pow_finrank_eq_zero_of_isNilpotent
-- name    : GlobalTheory.LocalInv.pow_finrank_eq_zero_of_isNilpotent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:33:50.43301+00:00
-- url     : https://prove2.me/theorems/b66d6033-189d-5dcb-9272-50deb2092958
-- title:
--   Local Inv: pow finrank eq zero of is Nilpotent
-- statement:
--   The Local Inv construction uses the pow finrank eq zero of is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PowFinrankEqZeroOfIsNilpotent.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PowFinrankEqZeroOfIsNilpotent.lean#L13-L18

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowFinrankEqZeroOfIsNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Polynomial
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.LocalInv

theorem GlobalTheory.LocalInv.pow_finrank_eq_zero_of_isNilpotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {N : End ℂ V} (hN : IsNilpotent N) : N ^ finrank ℂ V = 0 := by sorry
