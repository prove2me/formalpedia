-- Prove2me | Theorems.hex_c0.hex_d7.Thm_GlobalTheory_WeylMinorDual_weyl_add
-- name    : GlobalTheory.WeylMinorDual.weyl_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:43:20.776576+00:00
-- url     : https://prove2.me/theorems/c0d77bda-c65c-5e56-b830-4cc6d768ee3b
-- title:
--   Weyl Minor Dual: weyl add
-- statement:
--   The Weyl Minor Dual construction uses the weyl add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L81-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L81-L111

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

theorem GlobalTheory.WeylMinorDual.weyl_add (R : Type) [CommRing R] (n e : ℕ) (μ : Fin n → ℕ) :
    weyl R n n le_rfl (fun r => μ r + e) = (weyl R n n le_rfl μ).map (LinearMap.mulRight R (gdet R n ^ e)) := by sorry
