-- Prove2me | Theorems.hex_be.hex_51.Thm_GlobalTheory_FockConjNeg_dRho_cj_neg
-- name    : GlobalTheory.FockConjNeg.dRho_cj_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:45:23.575112+00:00
-- url     : https://prove2.me/theorems/be517d7a-9ef9-58b9-a76d-65a484141db6
-- title:
--   Fock Conj Neg: d Rho cj neg
-- statement:
--   The Fock Conj Neg construction uses the d Rho cj neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjFockPureTensorMapNegFormSpaceEq.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjFockPureTensorMapNegFormSpaceEq.lean#L18-L30

import Mathlib
import Definitions.hex_24.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRepApply
import Definitions.hex_e4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFockPureTensorMapNegFormSpaceEq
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
open GlobalTheory GlobalTheory.FockConjNeg
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger

theorem GlobalTheory.FockConjNeg.dRho_cj_neg {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (θ : InfFam D) (S T : HSp D)
    (τ : D.what₂.Tau) (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) (g : WO (GlobalTheory.Grid.neg S) T → ℂ) :
    dRho (heisO ψ S T) θ τ z (cj id g) = cj id (dRho (heisO ψ (GlobalTheory.Grid.neg S) T) θ τ z g) := by sorry
