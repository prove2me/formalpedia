-- Prove2me | Theorems.hex_86.hex_35.Thm_GlobalTheory_WeylMinorDual_ten_gdet
-- name    : GlobalTheory.WeylMinorDual.ten_gdet
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:47:20.836766+00:00
-- url     : https://prove2.me/theorems/863579d7-6629-522a-87ef-10a8e985543e
-- title:
--   Weyl Minor Dual: ten gdet
-- statement:
--   The Weyl Minor Dual construction uses the ten gdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L304-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L304-L313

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

theorem GlobalTheory.WeylMinorDual.ten_gdet {K ι : Type} [Field K] [Fintype ι] (n : ℕ) (e : ι → ℕ) :
    (ten fun τ => gdet K n ^ e τ) = ∏ τ, frDet K n τ ^ e τ := by sorry
