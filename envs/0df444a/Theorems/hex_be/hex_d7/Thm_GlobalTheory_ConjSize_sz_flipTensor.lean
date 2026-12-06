-- Prove2me | Theorems.hex_be.hex_d7.Thm_GlobalTheory_ConjSize_sz_flipTensor
-- name    : GlobalTheory.ConjSize.sz_flipTensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:43:36.266676+00:00
-- url     : https://prove2.me/theorems/bed7e062-39cf-5519-904c-4aebfc1b4567
-- title:
--   Conj Size: sz flip Tensor
-- statement:
--   The Conj Size construction uses the sz flip Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ArchFlip.lean#L361-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ArchFlip.lean#L361-L405

import Mathlib
import Definitions.hex_c6.hex_4a.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchSz
import Definitions.hex_ba.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OppositePathLocalTotalTensorMemCoefficientField
import Definitions.hex_10.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRamifiedCharDetSingularMatrixCosetEqZero
import Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialFourierSumInverseOfLatticeDepth
import Definitions.hex_da.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlLatCongMove
import Definitions.hex_37.hex_64.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsMemKOEqStdFrameMulOfIsPrimFrameFin
import Definitions.hex_03.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarVolKOLeResCardPowOfCongruenceLe
import Definitions.hex_fe.hex_a9.Def_Development_AutomorphicArithmetic_DivisorFrames_UnramifiedCharacterInvariant
import Definitions.hex_c6.hex_8c.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchFlip
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_f8.hex_33.Thm_GlobalTheory_ConjSize_Sz_one
import Theorems.hex_ba.hex_c4.Thm_GlobalTheory_ConjSize_Un_one
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_fc.hex_7e.Thm_GlobalTheory_Square_IsAwayUnit_one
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
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil ValuativeRel Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasMat
open GlobalTheory GlobalTheory.ConjSize
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {K : Type} [Field K] {ι τ : K →+* ℂ}
variable [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.ConjSize.sz_flipTensor {G : Grid k} {ψ : AddChar k Circle} {ϖ : kˣ} {e : ℕ} (hϖ : IsUnif ϖ)
    (hψc : HasConductor ψ 1) (habs : ∀ u : kˣ, apow u (1 / 2) ∈ Set.range ι)
    (hψ : ∀ x : k, valuation k (((ϖ ^ e : kˣ) : k) * x) ≤ 1 → Un ι τ (ψ x : ℂ)) {i j M : ℕ}
    (hM : G.rank (i + 1, j + 1) ≤ M)
    (hν : CondLE ϖ e (G.nu i j)) (hram : ¬ IsUnram (G.nu i j)) (hνU : ∀ u, Un ι τ (G.nu i j u : ℂ)) {J : G.Level}
    (hJ : IsOpen (J (i, j) : Set (GL (Fin (G.rank (i, j))) k))) (hK : J (i, j) ≤ KO k _)
    (hC : glLatCong (ϖ ^ e) (SplitFlip.stdLat k _) ≤ J (i, j)) {γ : List Edge}
    (h1 : Edge.theta i j ∈ γ) (h2 : Edge.ex i j ∈ γ) {T : G.Args → ℂ} (hT : G.IsTensor ϖ e γ T) {B : ℝ}
    (hB : ∀ x, Sz ι τ (T x) B) (x : G.Args) :
    Sz ι τ (G.flipTensor .one ψ ϖ e i j J T x) ((resCard k : ℝ) ^ (6 * e * M ^ 2) * B) := by sorry
