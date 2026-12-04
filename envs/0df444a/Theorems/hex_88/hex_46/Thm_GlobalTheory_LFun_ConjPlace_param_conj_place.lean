-- Prove2me | Theorems.hex_88.hex_46.Thm_GlobalTheory_LFun_ConjPlace_param_conj_place
-- name    : GlobalTheory.LFun.ConjPlace.param_conj_place
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:16:09.382503+00:00
-- url     : https://prove2.me/theorems/88467ff6-f51b-5773-a9e4-57b00eb579cb
-- title:
--   Conj Place: param conj place
-- statement:
--   The Conj Place construction uses the param conj place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsSplitChartOfBasis.lean#L404-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsSplitChartOfBasis.lean#L404-L413

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.ConjPlace
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} {w w' : HeightOneSpectrum (𝓞 E)}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GLoc σ J v) V} {x : V} {B B' : Multiset ℂˣ}

theorem GlobalTheory.LFun.ConjPlace.param_conj_place (hE : IsCMExt F E σ) (hJ : IsHermND σ J) (hL : IsSelfDualAt σ J L v)
    (h : w.under (𝓞 F) = v) (ρ : Representation ℂ (GLoc σ J v) V) (B : Multiset ℂˣ) :
    (∀ (w' : HeightOneSpectrum (𝓞 E)) (h' : w'.under (𝓞 F) = v), w ≠ w' →
      (∀ x, IsParamVec σ J L h ρ x B → IsParamVec σ J L h' ρ x (B.map (·⁻¹))) ∧
      (HasParam σ J L h ρ B → HasParam σ J L h' ρ (B.map (·⁻¹)))) ∧
    (IsInertAt F E v w → (∀ x, IsParamVec σ J L h ρ x B → B.map (·⁻¹) = B) ∧
      (HasParam σ J L h ρ B → B.map (·⁻¹) = B)) ∧
    ∀ α : Fin (n / 2) → ℂˣ, (bcParam n α).map (·⁻¹) = bcParam n α := by sorry
