-- Prove2me | Theorems.hex_cc.hex_e5.Thm_GlobalTheory_log_det_gram_add_le_of_adapted_frame
-- name    : GlobalTheory.log_det_gram_add_le_of_adapted_frame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:36:51.113014+00:00
-- url     : https://prove2.me/theorems/cce536f6-9f72-5ce2-b501-573b8c5b8994
-- title:
--   Global Theory: log det gram add le of adapted frame
-- statement:
--   The Global Theory construction uses the log det gram add le of adapted frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogDetGramAppendLe.lean#L35-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogDetGramAppendLe.lean#L35-L84

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_5d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDetGramAppendLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory
open Matrix

theorem GlobalTheory.log_det_gram_add_le_of_adapted_frame (K : Type) [Field K] [NumberField K] (m m' : ℕ)
    (h : HermFam K (Fin m → K)) (h' : HermFam K (Fin m' → K))
    (q : (Fin m → K) →ₗ[K] (Fin m' → K)) (C : ℝ) (hC : 0 < C) (σ : K →+* ℂ) (s t : ℕ)
    (a : Fin s → Fin m → K) (b : Fin t → Fin m → K)
    (hab : LinearIndependent K (Fin.append a b)) (hqb : LinearIndependent K (q ∘ b))
    (hqa : ∀ i, q (a i) = 0)
    (hpsd : ((C : ℂ) • h.gram σ (Fin.append a b) -
      h'.gram σ (q ∘ Fin.append a b)).PosSemidef) :
    Real.log (h.gram σ a).det.re + Real.log (h'.gram σ (q ∘ b)).det.re ≤
      Real.log (h.gram σ (Fin.append a b)).det.re + t * Real.log C := by sorry
