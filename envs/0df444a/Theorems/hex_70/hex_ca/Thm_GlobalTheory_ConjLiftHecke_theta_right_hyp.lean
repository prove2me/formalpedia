-- Prove2me | Theorems.hex_70.hex_ca.Thm_GlobalTheory_ConjLiftHecke_theta_right_hyp
-- name    : GlobalTheory.ConjLiftHecke.theta_right_hyp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:49:05.637032+00:00
-- url     : https://prove2.me/theorems/70ca6ac6-dc62-5bf4-95d7-4c16df94f45e
-- title:
--   Conj Lift Hecke: theta right hyp
-- statement:
--   The Conj Lift Hecke construction uses the theta right hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugateThetaLiftMatchedHeckeCombination.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugateThetaLiftMatchedHeckeCombination.lean#L46-L55

import Mathlib
import Definitions.hex_9d.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ConjScalarThm
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Definitions.hex_6f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaPForms
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFormsSpherical
import Definitions.hex_8e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateDatumFockVectorsIsVacuumOffLevelStatement
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvalInjective
import Definitions.hex_dd.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateThetaLiftMatchedHeckeCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjLiftHecke
variable {D : D7}

theorem GlobalTheory.ConjLiftHecke.theta_right_hyp {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    {P : Pl D.host.E} (hfix : GlobalTheory.Hk3.VacFix ψ om P) {ν : Measure (GA D S)} {𝓕 : Set (GA D S)}
    {φ : GA D S → (WO S T → ℂ)} (hφ : ∀ h, GlobalTheory.Hk3.IsVacAt ψ S T P (φ h)) {u : GA D T → ℂ}
    (hu : ∀ g, u g = ∫ h in 𝓕, thetaKO om h g (φ h) ∂ν) : ∀ k ∈ GlobalTheory.Hk3.hyp T P, ∀ g, u (g * k) = u g := by sorry
