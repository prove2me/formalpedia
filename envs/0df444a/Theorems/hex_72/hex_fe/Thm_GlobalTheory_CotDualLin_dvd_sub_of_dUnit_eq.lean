-- Prove2me | Theorems.hex_72.hex_fe.Thm_GlobalTheory_CotDualLin_dvd_sub_of_dUnit_eq
-- name    : GlobalTheory.CotDualLin.dvd_sub_of_dUnit_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:19:39.85987+00:00
-- url     : https://prove2.me/theorems/72fec622-d773-5fa0-9697-d2fcfa159f6f
-- title:
--   Cot Dual Lin: dvd sub of d Unit eq
-- statement:
--   The Cot Dual Lin construction uses the dvd sub of d Unit eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdSubOfDUnitEq.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdSubOfDUnitEq.lean#L32-L47

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdSubOfDUnitEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
open GlobalTheory GlobalTheory.CotDualLin

theorem GlobalTheory.CotDualLin.dvd_sub_of_dUnit_eq : ∀ (O A : Type) [CommRing O] [CommRing A] [HopfAlgebra O A] [Coalgebra.IsCocomm O A]
    [Module.Finite O A] [Module.Projective O A] (a : A) (q : O) (t : A ⊗[O] A),
    Coalgebra.comul (R := O) a = a ⊗ₜ[O] (1 : A) + (1 : A) ⊗ₜ[O] a + q • t →
    ∀ φ ψ : CartierDual O A, PDiv.dUnit O φ = PDiv.dUnit O ψ → q ∣ φ a - ψ a := by sorry
