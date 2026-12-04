-- Prove2me | Theorems.hex_bb.hex_95.Thm_GlobalTheory_WeylMinorDual_rowDiv_mul_gdet_pow
-- name    : GlobalTheory.WeylMinorDual.rowDiv_mul_gdet_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:54:01.037857+00:00
-- url     : https://prove2.me/theorems/bb9533c1-ebdf-5507-8131-e75d99399494
-- title:
--   Weyl Minor Dual: row Div mul gdet pow
-- statement:
--   The Weyl Minor Dual construction uses the row Div mul gdet pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L48-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L48-L62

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

theorem GlobalTheory.WeylMinorDual.rowDiv_mul_gdet_pow (R : Type) [CommRing R] (n e : ℕ) (a b : Fin n) :
    ∃ u : ℕ → R, u 0 = 1 ∧ ∀ (k : ℕ) (f : MvPolynomial (Fin n × Fin n) R),
      rowDiv R a b k (f * gdet R n ^ e) =
        ∑ i ∈ Finset.range (k + 1), u (k - i) • (rowDiv R a b i f * gdet R n ^ e) := by sorry
