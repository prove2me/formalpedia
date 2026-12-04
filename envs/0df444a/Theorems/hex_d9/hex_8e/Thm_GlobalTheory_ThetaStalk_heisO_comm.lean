-- Prove2me | Theorems.hex_d9.hex_8e.Thm_GlobalTheory_ThetaStalk_heisO_comm
-- name    : GlobalTheory.ThetaStalk.heisO_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:36.4689+00:00
-- url     : https://prove2.me/theorems/d98e4a3b-cca5-5e0b-8cea-37090a23e3c2
-- title:
--   Theta Stalk: heis O comm
-- statement:
--   The Theta Stalk construction uses the heis O comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaFunctionZeroOfInvariantFunctionals.lean#L249-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaFunctionZeroOfInvariantFunctionals.lean#L249-L256

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_7a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsAlt
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionZeroOfInvariantFunctionals
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_SplitScalar_heisO_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
noncomputable section
open GlobalTheory GlobalTheory.ThetaStalk
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem GlobalTheory.ThetaStalk.heisO_comm (u t : WO S T) (f : WO S T → ℂ) :
    heisO ψ S T u (heisO ψ S T t f) = ψ (symplO S T u t) • heisO ψ S T t (heisO ψ S T u f) := by sorry
