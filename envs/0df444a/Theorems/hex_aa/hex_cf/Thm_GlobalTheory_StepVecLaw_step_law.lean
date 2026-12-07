-- Prove2me | Theorems.hex_aa.hex_cf.Thm_GlobalTheory_StepVecLaw_step_law
-- name    : GlobalTheory.StepVecLaw.step_law
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T22:48:26.109414+00:00
-- url     : https://prove2.me/theorems/aacf672f-8035-5f8b-af9a-48e650448eb5
-- title:
--   Step Vec Law: step law
-- statement:
--   The Step Vec Law construction uses the step law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StepVectorLiftPairFlagLevelRealizedChain.lean#L213-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StepVectorLiftPairFlagLevelRealizedChain.lean#L213-L264

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_6a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnrOffOne
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_8e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsThetaStatement
import Definitions.hex_6b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmulStatement
import Definitions.hex_5f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EigenOfLocalComponentsFiniteAdelicPairStatement
import Definitions.hex_33.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHomLatticeIffFrameStabilizerActMemStatement
import Definitions.hex_b3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentComponentMemFrameStabilizerStatement
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralUnitDeterminantAtIdempotentResidueStatement
import Definitions.hex_5e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorFixesLatticeVacuumNonsplitUnramifiedStatement
import Definitions.hex_28.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdempotentUnderEqOfLiesOverStatement
import Definitions.hex_b5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlaceDatumBlockTriangularMoveStatement
import Definitions.hex_39.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistPlaceDatumParabolicMoveStatement
import Definitions.hex_6c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReductionsStatement
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdeleCharRestrictLocalUnitsResidueCharStatement
import Definitions.hex_c0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedAtPlaceIdempotentOfHeckeCharUnramifiStatement
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersUnramifiedOffLevelPlacesStatement
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCharFamIsVacVec
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StepVecLaw
open GlobalTheory.StepLaw
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
  {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {βS : GL (Fin S.rank) (Lev.EAf D)} {βT : GL (Fin T.rank) (Lev.EAf D)} {f₀ f : WO S T → ℂ}
set_option maxHeartbeats 1000000
open Classical

theorem GlobalTheory.StepVecLaw.step_law (hW : IsWeilDatumO ψ S T χS χT om) (kS : S.SigOK) (kT : T.SigOK)
    (cS : ∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) (cT : ∀ τ, IsCartanInv (gramAt D T τ) (sT τ))
    (dS : IsSelfDualC S ΛS) (dT : IsSelfDualC T ΛT) (fS : IsFrame βS ΛS) (fT : IsFrame βT ΛT)
    {r t k : ℕ} (ha : r ≤ S.rank) (hb : r ≤ T.rank) (eS : S.rank = r + k * t) (eT : T.rank = r + (k + 1) * t)
    {Pg Q : Finset (Pl D.host.E)} (hd : Disjoint Pg Q) {χ : ℕ → ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ}
    {ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ}
    (hv : IsStepVecOf ψ θ S T sS sT ΛS ΛT βS βT (datY S.rank r t k ha Pg Q (LevelP.triv Pg r ℂ) χ ξ Frm.B) (χ (k + 1)) Q ξ f₀ f)
    (hG : ∀ PP ∈ Pg, ResAt χS PP (χ (k + 1) PP)⁻¹ ∧ ResAt χT PP (χ (k + 1) PP)⁻¹)
    (hQ : ∀ PP ∈ Q, ResAt χS PP (ξ PP) ∧ ResAt χT PP (ξ PP)) (uS : UnrOff χS (Pg ∪ Q)) (uT : UnrOff χT (Pg ∪ Q))
    {g0 : G0 Pg r} {g : GA D S} {h : GA D T}
    (hg : IsLevelLift S βS (datY S.rank r t k ha Pg Q (LevelP.triv Pg r ℂ) χ ξ Frm.B) g0 g)
    (hh : IsLevelLift T βT (datY T.rank r t (k + 1) hb Pg Q (LevelP.triv Pg r ℂ) χ ξ Frm.B) g0 h) :
    (levChi S βS (flagL (datY S.rank r t k ha Pg Q (LevelP.triv Pg r ℂ) χ ξ Frm.B)) g)⁻¹ • om (g, h) f =
      (levChi T βT (flagL (datY T.rank r t (k + 1) hb Pg Q (LevelP.triv Pg r ℂ) χ ξ Frm.B)) h)⁻¹ • f := by sorry
