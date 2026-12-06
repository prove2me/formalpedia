-- Prove2me | Theorems.hex_be.hex_21.Thm_GlobalTheory_RowVertexInv_FactorTheta_om_theta_eq
-- name    : GlobalTheory.RowVertexInv.FactorTheta.om_theta_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:15:44.109399+00:00
-- url     : https://prove2.me/theorems/be2154ca-7088-5b61-bd05-d7eafa232a83
-- title:
--   Factor Theta: om theta eq
-- statement:
--   The Factor Theta construction uses the om theta eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VecOfEqIntertwiner.lean#L23-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VecOfEqIntertwiner.lean#L23-L52

import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEqSum
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovFn
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionSchrodingerModelFiniteIdempotent
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_57.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaAtOfVac
import Definitions.hex_a4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHomLatticeIffFrameStabilizerActMem
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_68.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatedLevelElementKeepsStandardLatticeStatement
import Definitions.hex_44.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiArrowPairMovesStandardVacuumByScalarStatement
import Definitions.hex_49.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VecOfEqIntertwiner
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.RowVertexInv
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.RowVertexInv GlobalTheory.RowVertexInv.FactorTheta
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}

theorem GlobalTheory.RowVertexInv.FactorTheta.om_theta_eq {ψ : AddChar (AF D.host.F) ℂ} {S' T' : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S' × GA D T' →* Module.End ℂ (WO S' T' → ℂ)} (hW : IsWeilDatumO ψ S' T' χS χT om) {e : AE D}
    (he : e * e = e) (hinf : infPart D e = 0) {ΛS : Submodule (𝓞 D.host.E) (Fin S'.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T'.rank → D.host.E)} (hS : IsSelfDualC S' ΛS) (hT : IsSelfDualC T' ΛT)
    {f₀ : WO S' T' → ℂ} (hf₀ : IsThetaFunO ψ S' T' f₀) (g : GA D S' × GA D T')
    (hΛ : ∀ u, u ∈ latO S' T' (ΛS : Set _) (ΛT : Set _) (fun _ => True) ↔
      actO S' T' g.1 g.2 u ∈ latO S' T' (ΛS : Set _) (ΛT : Set _) (fun _ => True))
    {c : ℂ} (hc : c ≠ 0) (h0 : om g f₀ = c • f₀) {Tm : (WO S' T' → ℂ) →ₗ[ℂ] (WO S' T' → ℂ)}
    (hTm : IsPlaceModel ψ (symplO S' T') (heisO ψ S' T') e (latO S' T' (ΛS : Set _) (ΛT : Set _) (fun _ => True)) 1 f₀ Tm)
    {Φ f : WO S' T' → ℂ}
    (hf : IsThetaAt ψ (symplO S' T') (heisO ψ S' T') e (latO S' T' (ΛS : Set _) (ΛT : Set _) (fun _ => True)) 1 f₀ Φ f) :
    om g f = Tm (c • fun x => Φ (actO S' T' g⁻¹.1 g⁻¹.2 x)) := by sorry
