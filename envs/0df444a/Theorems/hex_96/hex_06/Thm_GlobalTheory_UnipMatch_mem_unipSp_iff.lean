-- Prove2me | Theorems.hex_96.hex_06.Thm_GlobalTheory_UnipMatch_mem_unipSp_iff
-- name    : GlobalTheory.UnipMatch.mem_unipSp_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:18:55.194555+00:00
-- url     : https://prove2.me/theorems/96068a48-a2d4-50a2-8697-26dac3e202a7
-- title:
--   Unip Match: mem unip Sp iff
-- statement:
--   The Unip Match construction uses the mem unip Sp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentSiegelSetIff.lean#L121-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentSiegelSetIff.lean#L121-L145

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentSiegelSetIff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open Formalism.UG (cT)
open GlobalTheory.ThKLiftCusp
noncomputable section
open GlobalTheory GlobalTheory.UnipMatch
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.UnipMatch.mem_unipSp_iff : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (B : Base F E) (d : ℕ) (W : Spc F E d) (r s : ℕ), W.IsSkew σ B r s →
    ∀ (c : E) (hc : c ≠ 0) (j : ℕ) (Y : Matrix (Fin d) (Fin j) E),
      (∀ k l, form σ W.J (fun i => Y i k) (fun i => Y i l) = 0) →
      ∀ g : UA σ W.J, g ∈ GlobalTheory.ThKLiftCusp.unipSp σ W Y ↔ toGAd hσ W.J hc g ∈ GlobalTheory.SiegelSet.unipRad σ (c • W.J.map σ) Y := by sorry
