-- Prove2me | Theorems.hex_a1.hex_96.Thm_GlobalTheory_ConjSize_sz_phiA
-- name    : GlobalTheory.ConjSize.sz_phiA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:42:32.075039+00:00
-- url     : https://prove2.me/theorems/a1968b30-c92f-5ca4-89d9-296b89c38d4b
-- title:
--   Conj Size: sz phi A
-- statement:
--   The Conj Size construction uses the sz phi A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ArchFlip.lean#L264-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ArchFlip.lean#L264-L359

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
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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

theorem GlobalTheory.ConjSize.sz_phiA {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] {a' : ℕ}
    {J : Subgroup (GL (Fin a') k)} (hJo : IsOpen (J : Set (GL (Fin a') k))) (hJK : J ≤ KO k (Fin a')) (σ : A ⊕ Fin a' ≃ D)
    (ν : kˣ →* ℂˣ) {ϖ : kˣ} {e : ℕ} (hϖ : IsUnif ϖ) (hJ : glLatCong (ϖ ^ e) (SplitFlip.stdLat k (Fin a')) ≤ J)
    (hν : CondLE ϖ e ν) (hram : ¬ IsUnram ν) (hνU : ∀ u, Un ι τ (ν u : ℂ)) (habs : ∀ u : kˣ, apow u (1 / 2) ∈ Set.range ι)
    (P : Finset D) {Ψ : Matrix (Fin a') D k → ℂ} (hΨ : HasDepth ϖ e (blockLat ϖ e P) Ψ) {B : ℝ} (hB : ∀ Y, Sz ι τ (Ψ Y) B)
    (X : Matrix A D k) : Sz ι τ (phiA (haarVol J) σ ν ϖ e (blockLat ϖ e P) Ψ X)
      ((resCard k : ℝ) ^ (e * a' * Fintype.card D + 2 * e * a' * a') * B) := by sorry
