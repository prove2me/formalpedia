-- Prove2me | Theorems.hex_59.hex_30.Thm_GlobalTheory_TamOneInert_main
-- name    : GlobalTheory.TamOneInert.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:00:11.755247+00:00
-- url     : https://prove2.me/theorems/5930b3ee-0c29-5ae2-8d7b-22d118e7ea89
-- title:
--   Tam One Inert: main
-- statement:
--   The Tam One Inert construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardReductionUnitaryEqSuMat.lean#L28-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardReductionUnitaryEqSuMat.lean#L28-L60

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardReductionUnitaryEqSuMat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.TamOneInert

theorem GlobalTheory.TamOneInert.main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))), Set.ncard ((fun g : Matrix (Fin r) (Fin r) (𝓞 E) => g.map (Ideal.Quotient.mk (v.asIdeal.map (algebraMap _ (𝓞 E))))) '' {g | g.det - 1 ∈ v.asIdeal.map (algebraMap _ (𝓞 E)) ∧ ∀ a b, (gᵀ * g.map (IsCMField.ringOfIntegersComplexConj E) - 1) a b ∈ v.asIdeal.map (algebraMap _ (𝓞 E))}) = Nat.card (suMat (𝓞 E ⧸ extIdeal v) (resConj v) r) := by sorry
