-- Prove2me | Theorems.hex_70.hex_da.Thm_GlobalTheory_CMEquiv_eq_or_eq_conj
-- name    : GlobalTheory.CMEquiv.eq_or_eq_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:05:41.872377+00:00
-- url     : https://prove2.me/theorems/70dae356-21cf-5391-a6e5-87abe72a659b
-- title:
--   CMEquiv: eq or eq conj
-- statement:
--   The CMEquiv construction uses the eq or eq conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeRealEmbeddingEquiv.lean#L28-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeRealEmbeddingEquiv.lean#L28-L62

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeRealEmbeddingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
noncomputable section
open GlobalTheory GlobalTheory.CMEquiv
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CMEquiv.eq_or_eq_conj (σ σ' : E →+* ℂ) (h : ∀ x : FR E, σ' (x : E) = σ (x : E)) :
    σ' = σ ∨ σ' = ComplexEmbedding.conjugate σ := by sorry
