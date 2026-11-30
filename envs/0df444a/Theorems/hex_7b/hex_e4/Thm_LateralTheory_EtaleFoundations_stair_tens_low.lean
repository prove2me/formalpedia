-- Prove2me | Theorems.hex_7b.hex_e4.Thm_LateralTheory_EtaleFoundations_stair_tens_low
-- name    : LateralTheory.EtaleFoundations.stair_tens_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:11.03061+00:00
-- url     : https://prove2.me/theorems/7be40b9e-7c84-4dcd-b655-06ad2b106d86
-- title:
--   Etale Foundations: stair tens low
-- statement:
--   The Etale Foundations construction uses the stair tens low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorCyclesLocallyLiftOfRowExactAndDescent.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorCyclesLocallyLiftOfRowExactAndDescent.lean#L27-L36

import Definitions.hex_04.hex_cf.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexLocallyExactOfLiftedSections
import Definitions.hex_85.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleTensorCyclesLocallyLiftOfRowExactAndDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.stair_tens_low {R : Type} [CommRing R] {C J : Cx R} (a : ℤ) [C.IsStrictlyGE a] {U : Scheme.{0}} {w : ℤ}
    (x : Tens C J U w) (p : {p : ℤ × ℤ // p.1 + p.2 = w}) (hp : p.1.1 < a) : x p = 0 := by sorry
