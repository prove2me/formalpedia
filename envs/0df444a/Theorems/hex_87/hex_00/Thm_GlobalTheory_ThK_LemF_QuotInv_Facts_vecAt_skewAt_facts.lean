-- Prove2me | Theorems.hex_87.hex_00.Thm_GlobalTheory_ThK_LemF_QuotInv_Facts_vecAt_skewAt_facts
-- name    : GlobalTheory.ThK.LemF.QuotInv.Facts.vecAt_skewAt_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:44:57.786579+00:00
-- url     : https://prove2.me/theorems/8700f68d-e1d5-5724-8a8c-d547e319b1ec
-- title:
--   Facts: vec At skew At facts
-- statement:
--   The Facts construction uses the vec At skew At facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpacesBorelPolish.lean#L11-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpacesBorelPolish.lean#L11-L43

import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_ce.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpacesBorelPolish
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.Facts

theorem GlobalTheory.ThK.LemF.QuotInv.Facts.vecAt_skewAt_facts : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (m : ℕ) (v : Pl F),
    (LocallyCompactSpace (vecAt F E m (evFin F v)) ∧ SecondCountableTopology (vecAt F E m (evFin F v)) ∧
      T2Space (vecAt F E m (evFin F v)) ∧ BorelSpace (vecAt F E m (evFin F v))) ∧
    (LocallyCompactSpace (skewAt σ (evFin F v)) ∧ SecondCountableTopology (skewAt σ (evFin F v)) ∧
      T2Space (skewAt σ (evFin F v)) ∧ BorelSpace (skewAt σ (evFin F v))) := by sorry
