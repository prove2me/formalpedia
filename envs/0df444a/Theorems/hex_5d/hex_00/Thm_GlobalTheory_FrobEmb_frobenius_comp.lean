-- Prove2me | Theorems.hex_5d.hex_00.Thm_GlobalTheory_FrobEmb_frobenius_comp
-- name    : GlobalTheory.FrobEmb.frobenius_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:53:18.436198+00:00
-- url     : https://prove2.me/theorems/5d009b35-b59a-51da-9d68-bfa3276b2934
-- title:
--   Frob Emb: frobenius comp
-- statement:
--   The Frob Emb construction uses the frobenius comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPowerEmbedding.lean#L27-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPowerEmbedding.lean#L27-L66

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula
set_option linter.style.haveILetI false
open GlobalTheory GlobalTheory.FrobEmb

theorem GlobalTheory.FrobEmb.frobenius_comp (E : Type) [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
    (k : Type) [Field k] [CharP k p] [PerfectRing k p] (hu : ¬ p ∣ (discr E).natAbs) (σ : E ≃ₐ[ℚ] E)
    (hσ : ∀ (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})], IsArithFrobAt ℤ σ P)
    (τ : E →+* FractionRing (WittVector p k)) (x : E) :
    WittVector.FractionRing.frobenius p k (τ x) = τ (σ x) := by sorry
