-- Prove2me | Theorems.hex_5d.hex_12.Thm_GlobalTheory_MtId_side_read
-- name    : GlobalTheory.MtId.side_read
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T09:08:07.827172+00:00
-- url     : https://prove2.me/theorems/5d12f949-f4d1-560c-b4fe-ae61c42260e7
-- title:
--   Mt Id: side read
-- statement:
--   The Mt Id construction uses the side read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRangeEquiv.lean#L65-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRangeEquiv.lean#L65-L113

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_74.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideIn
import Definitions.hex_08.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SwapCastEqSwapAE
import Definitions.hex_4d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtLvlFormMemCutSp
import Definitions.hex_5d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorKeepsRationalIntegralLevelFormsStatement
import Definitions.hex_fa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecialStatement
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedLevelEqParahoricWithTupleCharacterStatement
import Definitions.hex_b2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProdLevelStdFrameTwoBlockUnipotentLevelStatement
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRationalGLOfUnitaryGroupGramUnitGram
import Definitions.hex_61.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLevelFormsIffStdGroupTypeSpaceStatement
import Definitions.hex_c9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlacesUnder
import Definitions.hex_78.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelUnipotentGenericCharTypePlaceStatement
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientSpaceDefiniteFormIrreducibleAlgebraicStatement
import Definitions.hex_8b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfOfLamLdefEqParamV
import Definitions.hex_41.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitFrame
import Definitions.hex_9c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfFinite
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqPlMapOfConj
import Definitions.hex_fc.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevOfAll
import Definitions.hex_c3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteGroupGoodSetLevelsCharactersStatement
import Definitions.hex_66.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftFormsAdelicDecoratedLatticesStatement
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Definitions.hex_e7.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsWtOfParUnique
import Definitions.hex_e4.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeEquiv
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_6c.hex_b7.Thm_GlobalTheory_Mass_UnimodLoc_gram
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.MtId
variable {D : D7}

theorem GlobalTheory.MtId.side_read {V : HSp D} {n : ℕ} (hn : V.rank = n) {β : GL (Fin V.rank) (EAf D)} (hβ : β = 1) {c : CoefA V} {j : ℕ}
    {hr : D.R.r ≤ V.rank} (hr' : D.R.r ≤ n) {Pg Q : Finset (Pl D.host.E)} {chi xi : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ}
    {ψ : ∀ PP : Pl D.host.E, AddChar (kP PP) ℂ} (u : SideIn V β c j hr Pg Q chi xi ψ) (hg : V.gram = 1)
    (hs : Seed.FrmC.StdLat V) {P : principalLevelFrame.RowPsi V V.rank} (hP : UnitFr P)
    (Lv : LevelP Pg D.R.r ℂ) (hLv : levPOf u.eG D.what₂.embLL u.P₀ u.ψ₀ = Lv) :
    ∃ (a : NG.AlgWt D.host.E n) (eW : a.W ≃ₗ[ℂ] c.W)
      (Φ : (Fin u.dim → D.what₂.LL) →ₛₗ[D.what₂.embLL] (Formalism.AUTREP.GAf D.host.E n → a.W)),
      (∀ (a' : NG.AlgWt D.host.E n) (τ : D.what₂.Tau) (lam0 : Fin n → ℤ), a.IsDual a' → a'.HWAt (Formalism.L2.embT D τ) lam0 →
        lam0 = (Bridge.lamLdef (D := D) n j τ).w) ∧
      (∀ (g : ReciprocityTheory.Aut.GQ D.host.E n), ∀ γ ∈ Formalism.L2.Theta.GQ V, finHom V γ = finHom V ((castFr hn P).ψ g) →
        ∀ v, eW (a.ρ g v) = c.ρ γ (eW v)) ∧
      (∀ x g, eW (Φ x g) = u.fn x (toGf (castFr hn P) g)) ∧
      (LinearIndependent ℂ fun k => Φ (Pi.single k 1)) ∧
      Submodule.span ℂ (Set.range fun k => Φ (Pi.single k 1)) =
        NG.TypeSp a.ρ (stdJ (datV D n hr' Pg Q Lv chi xi)) (stdX (datV D n hr' Pg Q Lv chi xi)) ∧
      ∀ B, NG.HypOutside (stdJ (datV D n hr' Pg Q Lv chi xi)) (stdX (datV D n hr' Pg Q Lv chi xi)) B →
        ∀ (s : ReciprocityTheory.Aut.SplitPlace D.host.E) (ϖ : s.v.adicCompletion (maximalRealSubfield D.host.E)) (k : ℕ), s.v ∉ B →
          Formalism.AUTREP.IsUnif D.host.E s.v ϖ → 1 ≤ k → k ≤ n → ∀ x, ∃ x',
            Φ x' = NG.tN (stdJ (datV D n hr' Pg Q Lv chi xi)) s ϖ k (Φ x) ∧
            ∀ 𝔴 : HeightOneSpectrum (𝓞 D.what₂.LL), (∀ p : ℕ, p.Prime → s.Above p → (p : 𝓞 D.what₂.LL) ∉ 𝔴.asIdeal) →
              x ∈ u.nab → ∃ d : 𝓞 D.what₂.LL, d ∉ 𝔴.asIdeal ∧ d • x' ∈ u.nab := by sorry
