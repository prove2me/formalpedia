-- Prove2me | Theorems.hex_a4.hex_d9.Thm_GlobalTheory_LeviHC_BlockTriLine_entry_embArch
-- name    : GlobalTheory.LeviHC.BlockTriLine.entry_embArch
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:38:43.227798+00:00
-- url     : https://prove2.me/theorems/a4d9d488-6a9e-5c84-aaeb-e2c8b96059b4
-- title:
--   Block Tri Line: entry emb Arch
-- statement:
--   The Block Tri Line construction uses the entry emb Arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeBlockConjugate.lean#L156-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeBlockConjugate.lean#L156-L169

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeBlockConjugate
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.BlockTriLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {w : InfinitePlace F}

theorem GlobalTheory.LeviHC.BlockTriLine.entry_embArch (h : IsCMExt F E σ) (τ : EmbOver E w) {m : ℕ} (R : Matrix (Fin m) (Fin n) E)
    (Q : Matrix (Fin n) (Fin m) E) (b : Fin m → ℕ) (s : ℕ) (y : GArch σ J w)
    (hy : ∀ i j, b j < b i + s → (R.map τ.1 * (GlobalTheory.Orb.archMat σ J τ y - 1) * Q.map τ.1 : Matrix (Fin m) (Fin m) ℂ) i j = 0) :
    ∀ i j, b j < b i + s →
      (incM F R * (((embArch σ J w y).1 : GL (Fin n) (AE F E)).1 - 1 : Matrix (Fin n) (Fin n) (AE F E)) * incM F Q :
        Matrix (Fin m) (Fin m) (AE F E)) i j = 0 := by sorry
