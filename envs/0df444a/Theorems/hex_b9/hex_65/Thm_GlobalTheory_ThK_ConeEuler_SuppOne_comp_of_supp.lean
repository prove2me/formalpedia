-- Prove2me | Theorems.hex_b9.hex_65.Thm_GlobalTheory_ThK_ConeEuler_SuppOne_comp_of_supp
-- name    : GlobalTheory.ThK.ConeEuler.SuppOne.comp_of_supp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:35.433086+00:00
-- url     : https://prove2.me/theorems/b965f1be-494a-5156-b24b-3557c11507f2
-- title:
--   Supp One: comp of supp
-- statement:
--   The Supp One construction uses the comp of supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvIOneSubEInf.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvIOneSubEInf.lean#L52-L62

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIOneSubEInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeEuler GlobalTheory.ThK.ConeEuler.SuppOne
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.ConeEuler.SuppOne.comp_of_supp (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (X : Spc F E n) (g : UA σ X.J) :
    (∀ v : Pl F, g ∈ UAt σ X (evFin F v) → compAt σ X.J v g = g ∧ compArch σ X.J g = 1 ∧
      ∀ w : Pl F, w ≠ v → compAt σ X.J w g = 1) ∧
    (g ∈ UAt σ X (evI F) → compArch σ X.J g = g ∧ ∀ v : Pl F, compAt σ X.J v g = 1) := by sorry
