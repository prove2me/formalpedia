-- Prove2me | Theorems.hex_67.hex_ad.Thm_GlobalTheory_ThK_MidPair_exists_midPair
-- name    : GlobalTheory.ThK.MidPair.exists_midPair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:15:49.774489+00:00
-- url     : https://prove2.me/theorems/67ad56bd-8434-5634-9f00-22f240d75fe8
-- title:
--   Mid Pair: exists mid Pair
-- statement:
--   The Mid Pair construction uses the exists mid Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModelPairOfTriples.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModelPairOfTriples.lean#L14-L34

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
import Definitions.hex_82.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelPairOfTriples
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.MidPair

theorem GlobalTheory.ThK.MidPair.exists_midPair : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (X : Chars F E) (om : Rep σ G.V G.W)
    (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∃ (M₂ : Model σ G.V G₁.W) (om₂ : Rep σ G.V G₁.W),
      IsPair B M₂ X.β (X.β / X.α) om₂ (b + 2 - G.p) G.p (b + a' - (G₁.p + G₁.q)) (G₁.p + G₁.q) := by sorry
