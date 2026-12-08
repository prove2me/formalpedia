-- Prove2me | Theorems.hex_88.hex_4a.Thm_GlobalTheory_VacCjNeg_dRho_cj
-- name    : GlobalTheory.VacCjNeg.dRho_cj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:41:37.831805+00:00
-- url     : https://prove2.me/theorems/884ae6f3-a204-5aa4-87e5-50f798cf7dbe
-- title:
--   Vac Cj Neg: d Rho cj
-- statement:
--   The Vac Cj Neg construction uses the d Rho cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsNonzeroFockVacuumConjUnitVacuumNegSpace.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsNonzeroFockVacuumConjUnitVacuumNegSpace.lean#L19-L31

import Mathlib
import Definitions.hex_24.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRepApply
import Definitions.hex_61.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsNonzeroFockVacuumConjUnitVacuumNegSpace
import Theorems.hex_cd.hex_93.Thm_GlobalTheory_FockAnalytic_OneStep_neg
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Chain.RealIt GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.VacCjNeg
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger

theorem GlobalTheory.VacCjNeg.dRho_cj {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (S T : HSp D) (θ : InfFam D)
    (τ : D.what₂.Tau) (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) (f : WO S T → ℂ) :
    dRho (heisO ψ S T) θ τ z (cj id f) = cj id (dRho (heisO ψ (GlobalTheory.Grid.neg S) T) θ τ z f) := by sorry
