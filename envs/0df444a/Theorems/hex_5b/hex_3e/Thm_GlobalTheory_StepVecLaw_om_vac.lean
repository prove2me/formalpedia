-- Prove2me | Theorems.hex_5b.hex_3e.Thm_GlobalTheory_StepVecLaw_om_vac
-- name    : GlobalTheory.StepVecLaw.om_vac
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:36:53.989098+00:00
-- url     : https://prove2.me/theorems/5b3e65f8-3ac5-571a-b539-2d1ba4dd4f03
-- title:
--   Step Vec Law: om vac
-- statement:
--   The Step Vec Law construction uses the om vac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StepVectorLiftPairFlagLevelRealizedChain.lean#L96-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StepVectorLiftPairFlagLevelRealizedChain.lean#L96-L175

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
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
  {βS : GL (Fin S.rank) (Lev.EAf D)} {βT : GL (Fin T.rank) (Lev.EAf D)} {f₀ : WO S T → ℂ}
set_option maxHeartbeats 1000000
open Classical

theorem GlobalTheory.StepVecLaw.om_vac (hW : IsWeilDatumO ψ S T χS χT om) (kS : S.SigOK) (kT : T.SigOK)
    (cS : ∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) (cT : ∀ τ, IsCartanInv (gramAt D T τ) (sT τ))
    (dS : IsSelfDualC S ΛS) (dT : IsSelfDualC T ΛT) (fS : IsFrame βS ΛS) (fT : IsFrame βT ΛT)
    (hf : IsVacO ψ θ S T sS sT ΛS ΛT f₀) {P : Finset (Pl D.host.E)} {e : AE D} (he : IsIdemSum e P)
    {aS aT : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ} (hS : ∀ PP ∈ P, ResAt χS PP (aS PP)) (hT : ∀ PP ∈ P, ResAt χT PP (aT PP))
    (uS : UnrOff χS P) (uT : UnrOff χT P) {g : GA D S} {h : GA D T} (hg : g ∈ GfC S) (hh : h ∈ GfC T)
    (sg : finE S g ∈ St βS) (sh : finE T h ∈ St βT) :
    om (g, h) f₀ = ((∏ PP ∈ P, (aT PP (Matrix.GeneralLinearGroup.det (redFn βS PP (finE S g))))⁻¹ *
      aS PP (Matrix.GeneralLinearGroup.det (redFn βT PP (finE T h))) : ℂˣ) : ℂ) • f₀ := by sorry
