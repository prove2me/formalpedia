-- Prove2me | Theorems.hex_61.hex_0e.Thm_GlobalTheory_HL_MovedTermPhase_main
-- name    : GlobalTheory.HL.MovedTermPhase.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:16:52.980482+00:00
-- url     : https://prove2.me/theorems/610ed5ed-bd08-5a7e-beec-c0b23b0a926c
-- title:
--   Moved Term Phase: main
-- statement:
--   The Moved Term Phase construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MovedTermLatticeIsGlobalTermPhase.lean#L44-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MovedTermLatticeIsGlobalTermPhase.lean#L44-L134

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_f0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsOrbitsHeightsAmplitudesInCoordinatesStatement
import Definitions.hex_15.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDatumEquivariantFlagIsometriesStatement
import Definitions.hex_99.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiOfEq
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_bf.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedRowLatticeTermIsLatticeStatement
import Definitions.hex_09.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularFrameChangeFromLinearAutStatement
import Definitions.hex_df.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimpleRootCoefEqSuperdiagonalSumFramesStatement
import Definitions.hex_82.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularMulInvSuperdiagonalSumSubStatement
import Definitions.hex_28.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalScalarMulEqDifferentGenMulThetaStatement
import Definitions.hex_c0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermWeightEqCharacterMulInvStatement
import Definitions.hex_26.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsLocalTermAtPlaceStatement
import Definitions.hex_f0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsGlobalTermPhase
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_a5.Thm_GlobalTheory_FlagUnipotent_main
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_75.hex_3b.Thm_GlobalTheory_HL_DatumOf_main
import Theorems.hex_2a.hex_e7.Thm_GlobalTheory_HL_FrameStabLat_main
import Theorems.hex_63.hex_56.Thm_GlobalTheory_HL_GamInv_main
import Theorems.hex_ae.hex_a9.Thm_GlobalTheory_HL_MovedTermLoc_main
import Theorems.hex_94.hex_e6.Thm_GlobalTheory_HL_PhaseProduct_main
import Theorems.hex_92.hex_4f.Thm_GlobalTheory_HL_StabConj_main
import Theorems.hex_72.hex_8d.Thm_GlobalTheory_HL_UniExt_main
import Theorems.hex_c5.hex_42.Thm_GlobalTheory_PowMulMemOrder_main
import Theorems.hex_43.hex_3e.Thm_GlobalTheory_PowSmulMem_main
import Theorems.hex_12.hex_a0.Thm_GlobalTheory_SlocCoef_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_10.hex_13.Thm_PI_CMT_main
import Theorems.hex_e7.hex_ab.Thm_PI_TrDualLocW_main
import Theorems.hex_0b.hex_16.Thm_PI_UnitaryGroupMassFormula_FlagGramNonneg_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.MovedTermPhase

theorem GlobalTheory.HL.MovedTermPhase.main : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), Formalism.MainNotions.S.Cnt.Stand D u u' → 4 * D.R.rS + 7 ≤ D.R.k → ∀ (w : Point D.host.E (D.R.rS + 1)) (F00 : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F'0 : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (FP : ∀ p : PlF D, LocNG.FPair (locH (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) p) D.R.rS), ZhatOM (ZhatL F00 F'0) = ptMat w → Gval F00 F'0 ≠ 0 → (∀ p, AtBase (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) p F00 F'0 (Tu D u) (Tu D u') (FP p) ∧ (FP p).RelG (LocNG.theta (Y.M p))) → ∀ (G : GFrames (placesOf (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D)) D.R.rS D.R.k) (c : GCoord (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) F00 F'0 FP G), ∀ (t₀ : TauC Y u u') (ρ : ((VS D).V ≃ₗ[D.host.E] (VS D).V)) (U U' : Formalism.L2.SG.PairVal.MatR D), MovesTo F00 F'0 (lf D (X.Fu u)) t₀.frame ρ U U' → G.IsTerm (G.datOf (c.lat ρ t₀.lam)) (c.lat ρ t₀.lam) ∧ ∀ ξ : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E), AdmWit t₀.lam (gS D) (lf D (X.Fu u)) t₀.frame ξ → G.om (G.datOf (c.lat ρ t₀.lam)) (c.lat ρ t₀.lam) = (Formalism.L2.SG.PairVal.psiInf (gS D) (Formalism.L2.SG.PairVal.sgUp U))⁻¹ * Formalism.L2.SG.PairVal.psiInf (gS D) (Formalism.L2.SG.PairVal.sgUp U') * (Formalism.L2.SG.PairVal.psiInf (gS D) (Formalism.L2.SG.PairVal.sgUp (ξ.map (algebraMap (𝓞 D.host.E) D.host.E))))⁻¹ := by sorry
