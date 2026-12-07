-- Prove2me | Theorems.hex_7a.hex_e6.Thm_GlobalTheory_FullRankCoinv_SpanProd_exists_local
-- name    : GlobalTheory.FullRankCoinv.SpanProd.exists_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:34:55.89359+00:00
-- url     : https://prove2.me/theorems/7ae64c85-3105-5c08-b44b-b78cde5ac17c
-- title:
--   Span Prod: exists local
-- statement:
--   The Span Prod construction uses the exists local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankInSpanSmallFProducts.lean#L165-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankInSpanSmallFProducts.lean#L165-L187

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantInducedIso
import Definitions.hex_b0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormOrbit
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaSurjective
import Definitions.hex_a9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecomposition
import Definitions.hex_b1.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableFullRankZeta
import Definitions.hex_5c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankInSpanSmallFProducts
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.SpanProd
open GlobalTheory.SplitFlip GlobalTheory.RankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k] {n d : ℕ}

theorem GlobalTheory.FullRankCoinv.SpanProd.exists_local (ν : kˣ →* ℂˣ) (hnd : n ≤ d) (hν : GlobalTheory.SmGL.IsSmoothChar ν) {ϖ : kˣ} (hϖ : IsUnif ϖ)
    {Y : Matrix (Fin n) (Fin d) k} (hY : Y.rank = n) :
    ∃ Ψ ∈ GlobalTheory.FullRankCoinv.fullRk k n d, ∃ m : ℕ, smallF (haarVol (GlobalTheory.SplitWeil.KO k (Fin n))) ν Ψ Y ≠ 0 ∧
      ∀ Z ∈ box ϖ Y (fun _ => m), smallF (haarVol (GlobalTheory.SplitWeil.KO k (Fin n))) ν Ψ Z =
        smallF (haarVol (GlobalTheory.SplitWeil.KO k (Fin n))) ν Ψ Y := by sorry
