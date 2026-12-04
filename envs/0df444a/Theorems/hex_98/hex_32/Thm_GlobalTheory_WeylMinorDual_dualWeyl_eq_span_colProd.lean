-- Prove2me | Theorems.hex_98.hex_32.Thm_GlobalTheory_WeylMinorDual_dualWeyl_eq_span_colProd
-- name    : GlobalTheory.WeylMinorDual.dualWeyl_eq_span_colProd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:46:19.45318+00:00
-- url     : https://prove2.me/theorems/9832169a-0516-5bf6-95a9-6b936e955160
-- title:
--   Weyl Minor Dual: dual Weyl eq span col Prod
-- statement:
--   The Weyl Minor Dual construction uses the dual Weyl eq span col Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L192-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L192-L206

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

theorem GlobalTheory.WeylMinorDual.dualWeyl_eq_span_colProd (R : Type) [CommRing R] [IsDomain R] (n : ℕ) (Y : YoungDiagram)
    (hY : Y.colLen 0 ≤ n) :
    dualWeyl R n n (fun r : Fin n => Y.rowLen r) = Submodule.span R (Set.range (colProd R n Y hY)) := by sorry
