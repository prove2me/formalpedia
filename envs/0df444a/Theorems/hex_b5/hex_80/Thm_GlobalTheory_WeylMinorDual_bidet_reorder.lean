-- Prove2me | Theorems.hex_b5.hex_80.Thm_GlobalTheory_WeylMinorDual_bidet_reorder
-- name    : GlobalTheory.WeylMinorDual.bidet_reorder
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:55:59.165671+00:00
-- url     : https://prove2.me/theorems/b580ca1b-d2c6-5316-9e75-013c687e7ee0
-- title:
--   Weyl Minor Dual: bidet reorder
-- statement:
--   The Weyl Minor Dual construction uses the bidet reorder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L141-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L141-L160

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.WeylMinorDual
open Formalism.GradedWeylDivisibility
open scoped Pointwise

theorem GlobalTheory.WeylMinorDual.bidet_reorder (R : Type) [CommRing R] (n : ℕ) {K K' : ℕ} (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ n)
    (sz' : Fin K' → ℕ) (hsz' : ∀ k, sz' k ≤ n) (h : shapeDeg (n := n) sz = shapeDeg sz')
    (I : ∀ k, Fin (sz k) → Fin n) (hI : ∀ k, StrictMono (I k)) :
    ∃ J : ∀ k, Fin (sz' k) ↪o Fin n, bideterminant R sz hsz I = bideterminant R sz' hsz' (fun k => J k) := by sorry
