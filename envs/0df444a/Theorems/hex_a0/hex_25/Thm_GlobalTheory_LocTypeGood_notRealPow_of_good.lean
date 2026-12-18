-- Prove2me | Theorems.hex_a0.hex_25.Thm_GlobalTheory_LocTypeGood_notRealPow_of_good
-- name    : GlobalTheory.LocTypeGood.notRealPow_of_good
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T05:01:45.86474+00:00
-- url     : https://prove2.me/theorems/a025d850-b6a0-596d-8772-443732213f69
-- title:
--   Loc Type Good: not Real Pow of good
-- statement:
--   The Loc Type Good construction uses the not Real Pow of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotRealPowOfGood.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotRealPowOfGood.lean#L19-L41

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Definitions.hex_fa.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnity
import Definitions.hex_2f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalRealPlaceScalingStatement
import Definitions.hex_70.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeHyperbolicPlaneResidueStatement
import Definitions.hex_a7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotRealPowOfGood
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.SplitUnitLift
open GlobalTheory GlobalTheory.LocTypeGood
attribute [local instance] GlobalTheory.LocalData.complRel
attribute [local instance] GlobalTheory.LocTypeGood.locFieldAt'

theorem GlobalTheory.LocTypeGood.notRealPow_of_good : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ v, X.Good v → ∀ τ : E →ₐ[F] Fv F v, NotRealPow τ X.α X.β := by sorry
