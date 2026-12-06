-- Prove2me | Theorems.hex_5d.hex_23.Thm_GlobalTheory_LeviEmbHC_extM_map
-- name    : GlobalTheory.LeviEmbHC.extM_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:37:17.088016+00:00
-- url     : https://prove2.me/theorems/5d234082-fd8e-5ff2-bbdc-be7ffc29a52d
-- title:
--   Levi Emb HC: ext M map
-- statement:
--   The Levi Emb HC construction uses the ext M map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicSecond.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicSecond.lean#L50-L55

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_9d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicSecond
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
open GlobalTheory GlobalTheory.LeviEmbHC
open Matrix GlobalTheory.DoubledPlaneEmb

theorem GlobalTheory.LeviEmbHC.extM_map {A B : Type} [CommRing A] [CommRing B] {m k : Type} [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] (ρ : A →+* B) (ι : Matrix m k A) (Q : Matrix k m A) (g : Matrix k k A) :
    (extM ι Q g).map ρ = extM (ι.map ρ) (Q.map ρ) (g.map ρ) := by sorry
