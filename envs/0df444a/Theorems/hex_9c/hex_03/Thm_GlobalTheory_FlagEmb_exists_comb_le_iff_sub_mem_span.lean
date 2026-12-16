-- Prove2me | Theorems.hex_9c.hex_03.Thm_GlobalTheory_FlagEmb_exists_comb_le_iff_sub_mem_span
-- name    : GlobalTheory.FlagEmb.exists_comb_le_iff_sub_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:57:57.704682+00:00
-- url     : https://prove2.me/theorems/9c03d5b9-0a9f-5823-9e39-7482a16a51fb
-- title:
--   Flag Emb: exists comb le iff sub mem span
-- statement:
--   The Flag Emb construction uses the exists comb le iff sub mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FramesAgreeOnLieEmbeddingChart.lean#L12-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FramesAgreeOnLieEmbeddingChart.lean#L12-L43

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_06.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentCombinationEigenAction
import Definitions.hex_73.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesAgreeOnLieEmbeddingChart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
noncomputable section
open GlobalTheory GlobalTheory.FlagEmb

theorem GlobalTheory.FlagEmb.exists_comb_le_iff_sub_mem_span {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (v : Fin n → M) (i : Fin n) (y : M) :
    (∃ cf : Fin n → R, (∀ j, i < j → cf j = 0) ∧ y = ∑ j, cf j • v j) ↔
      ∃ d : R, y - d • v i ∈ Submodule.span R (v '' {j | j < i}) := by sorry
