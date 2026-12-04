-- Prove2me | Theorems.hex_6f.hex_e6.Thm_GlobalTheory_T_coefficientGram_posSemidef_and_normAtPlace
-- name    : GlobalTheory.T.coefficientGram_posSemidef_and_normAtPlace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:14:43.563243+00:00
-- url     : https://prove2.me/theorems/6fe67f1c-c6ad-53bf-b03c-5b87502a6255
-- title:
--   T: coefficient Gram pos Semidef and norm At Place
-- statement:
--   The T construction uses the coefficient Gram pos Semidef and norm At Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientGramPosSemidefAndNormAtPlaceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientGramPosSemidefAndNormAtPlaceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bf.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientGramPosSemidefAndNormAtPlace
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_9e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientGramPosSemidefAndNormAtPlaceStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coefficientGram_posSemidef_and_normAtPlace : ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] [StarRing K] (ι : Type) [Fintype ι] (emb : ι → E →+* K) (n : ℕ) (lam : ι → DomWeight n) (σ : K →+* ℂ), ((Matrix.of fun i j => pairVr emb lam 1 (bVV K lam i) (bVV K lam j)).map σ).PosSemidef ∧ ∀ x : Formalism.L2.DIV.VV K lam, (∑ i, ∑ j, starRingEnd ℂ ((InfinitePlace.mk σ).embedding ((bVV K lam).repr x i)) * (InfinitePlace.mk σ).embedding (pairVr emb lam 1 (bVV K lam i) (bVV K lam j)) * (InfinitePlace.mk σ).embedding ((bVV K lam).repr x j)).re = sqAt σ lam x := by sorry
