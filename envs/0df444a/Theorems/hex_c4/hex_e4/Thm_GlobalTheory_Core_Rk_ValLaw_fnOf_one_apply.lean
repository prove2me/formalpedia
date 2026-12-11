-- Prove2me | Theorems.hex_c4.hex_e4.Thm_GlobalTheory_Core_Rk_ValLaw_fnOf_one_apply
-- name    : GlobalTheory.Core.Rk.ValLaw.fnOf_one_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T22:30:26.14593+00:00
-- url     : https://prove2.me/theorems/c4e403ff-cebb-556f-ae36-82c6e4e510c0
-- title:
--   Val Law: fn Of one apply
-- statement:
--   The Val Law construction uses the fn Of one apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KmapMemValCTrue.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KmapMemValCTrue.lean#L19-L22

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetStepEqZeroExample
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_c4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueChainComplexFormsStabiliserLaw
import Definitions.hex_09.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapMemValCTrue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Core.Rk
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.ValLaw
open Formalism.L2.Ker
open GlobalTheory.GO.ChSrc (trueWt nuEnd sS sD polFn fnPol)
open Formalism.L2.Forms (fnOf shiftOf ValC CSpan)
variable {X : Fields} {R : Ranks}

theorem GlobalTheory.Core.Rk.ValLaw.fnOf_one_apply {ι : Type} [Fintype ι] {n : ℕ} (G : ι → Matrix (Fin n) (Fin n) ℂ) (s : ι → ℤ)
    (P : MvPolynomial (ι × Fin n × Fin n) ℂ) (y : Formalism.L2.Forms.Frames G) :
    fnOf G s 1 P y = (∏ τ, (y.1 τ).det ^ s τ) * MvPolynomial.eval (fun x => y.1 x.1 x.2.1 x.2.2) P := by sorry
