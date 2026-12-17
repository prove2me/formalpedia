-- Prove2me | Theorems.hex_d2.hex_ec.Thm_GlobalTheory_CompanionTheory_WeilSiegel_NoFrame_W_eq_zero_of_obstruction
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.NoFrame.W_eq_zero_of_obstruction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:44:14.400197+00:00
-- url     : https://prove2.me/theorems/d2eca762-7fa4-54fa-bf77-1e5b1b6ab6db
-- title:
--   No Frame: W eq zero of obstruction
-- statement:
--   The No Frame construction uses the W eq zero of obstruction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameIntegralEqCoefficientNonrepresented.lean#L120-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameIntegralEqCoefficientNonrepresented.lean#L120-L187

import Mathlib
import Definitions.hex_72.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBlockNFZeroOne
import Definitions.hex_42.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfMulUnimodular
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesFactorizableRestrictionFinite
import Definitions.hex_ec.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveRationalInvariant
import Definitions.hex_1c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergTranslateThetaContinuousDifferentiable
import Definitions.hex_b4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegativeSchwartzBumpStatement
import Definitions.hex_82.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TamagawaFourierIntegrableStatement
import Definitions.hex_6a.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCoordinatesTracePairingStatement
import Definitions.hex_e3.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveOnSubspaceOpenStatement
import Definitions.hex_44.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityPullsBackToSubspaceStatement
import Definitions.hex_17.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramMapContinuousHermitianStatement
import Definitions.hex_df.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianScalarSequenceTendsZeroStatement
import Definitions.hex_16.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonrepresentedSignatureObstructionStatement
import Definitions.hex_14.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfHermEBijective
import Definitions.hex_bc.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralEqCoefficientNonrepresented
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.NoFrame
variable {D : D7}

theorem GlobalTheory.CompanionTheory.WeilSiegel.NoFrame.W_eq_zero_of_obstruction (r : ℕ) (V : HSp D) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D)
    (μ : Measure (Mx D V.rank r)) (lam : Measure (hermA D r)) (ν : Measure (GA D V))
    (φ : Mx D V.rank r → ℂ) (h : Hyp D r V ψ θ μ lam ν φ) (β : HermE D r) (ρ : D.what₂.Tau) (ε : ℝ)
    (S : Submodule ℂ (Fin r → ℂ)) (hε : ε = 1 ∨ ε = -1) (hS : NonnegOn ε (β.1.map (tauE D ρ)) S)
    (hT : ∀ T : Submodule ℂ (Fin V.rank → ℂ), PosOn ε (gramAt D V ρ) T →
      Module.finrank ℂ T < Module.finrank ℂ S) :
    W ψ V μ lam φ β = 0 := by sorry
