-- Prove2me | Theorems.hex_76.hex_5c.Thm_GlobalTheory_LiftFlatModel_thetaAt_sum
-- name    : GlobalTheory.LiftFlatModel.thetaAt_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:05:02.729826+00:00
-- url     : https://prove2.me/theorems/765c6b37-7662-5bfe-80fc-1479c360ce5a
-- title:
--   Lift Flat Model: theta At sum
-- statement:
--   The Lift Flat Model construction uses the theta At sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftVectorEqUnitMulDilatedFlatDatum.lean#L157-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftVectorEqUnitMulDilatedFlatDatum.lean#L157-L171

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_16.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftVectorIsThetaFunctionTwoStepModelStatement
import Definitions.hex_ab.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCompletedLatticeHalfIffFrameMatrixIntegralStatement
import Definitions.hex_8a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdjointFrameMatrixIntegralOfConjugateHalfStatement
import Definitions.hex_e0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentSumSelfDualFramesBoundStatement
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevel
import Definitions.hex_0e.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnderEqOfConj
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_16.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatrixIntegralIffUniformiserMultipleOnHalfStatement
import Definitions.hex_4b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHalfUniformiserFrameMatrixPrescribedReductStatement
import Definitions.hex_06.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNatIntegralFrameOfUniformizerMulStatement
import Definitions.hex_fc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SymplecticPairingHalfLatticesEqProdPrimitiveStatement
import Definitions.hex_9a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueTwistFactorEqUnitMulFlatFourierStatement
import Definitions.hex_e2.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftVectorEqUnitMulDilatedFlatDatum
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
open GlobalTheory GlobalTheory.LiftFlatModel
variable {D : D7} {m n : ℕ}

theorem GlobalTheory.LiftFlatModel.thetaAt_sum {ψ : AddChar (AF D.host.F) ℂ} {B : Mx D m n → Mx D m n → AF D.host.F}
    {hs : Mx D m n → (Mx D m n → ℂ) → (Mx D m n → ℂ)} {e : AE D} {Λ : AddSubgroup (Mx D m n)} {f₀ Φ f : Mx D m n → ℂ}
    (hθ : IsThetaAt ψ B hs e Λ 1 f₀ Φ f) {Y : Finset (Mx D m n)} {a : Mx D m n → ℂ} (hY : ∀ y ∈ Y, IsHalf (cA D e) y)
    (hΦ : ∀ t, Φ t = halfInd e Λ t * ∑ y ∈ Y, a y * ψ (B t y)) : f = ∑ y ∈ Y, a y • hs y f₀ := by sorry
