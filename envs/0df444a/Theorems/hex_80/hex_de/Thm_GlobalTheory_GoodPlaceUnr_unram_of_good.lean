-- Prove2me | Theorems.hex_80.hex_de.Thm_GlobalTheory_GoodPlaceUnr_unram_of_good
-- name    : GlobalTheory.GoodPlaceUnr.unram_of_good
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:02:56.05111+00:00
-- url     : https://prove2.me/theorems/80de0c34-6331-5b3d-b17c-0e53b881eef9
-- title:
--   Good Place Unr: unram of good
-- statement:
--   The Good Place Unr construction uses the unram of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedLocalCharactersGood.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedLocalCharactersGood.lean#L30-L37

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSignatureSum
import Definitions.hex_64.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalCharactersGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
open scoped TensorProduct
open GlobalTheory GlobalTheory.GoodPlaceUnr

theorem GlobalTheory.GoodPlaceUnr.unram_of_good : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ w : HeightOneSpectrum (𝓞 E), X.Good (w.under (𝓞 F)) →
      GlobalTheory.ThK.DetProd.IsUnramAt w (GlobalTheory.LFun.locChar X.α w) ∧ GlobalTheory.ThK.DetProd.IsUnramAt w (GlobalTheory.LFun.locChar X.β w) := by sorry
