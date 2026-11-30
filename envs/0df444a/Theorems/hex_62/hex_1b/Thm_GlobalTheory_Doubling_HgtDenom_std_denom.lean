-- Prove2me | Theorems.hex_62.hex_1b.Thm_GlobalTheory_Doubling_HgtDenom_std_denom
-- name    : GlobalTheory.Doubling.HgtDenom.std_denom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:10:08.925599+00:00
-- url     : https://prove2.me/theorems/621b7679-1933-5749-9650-7f3bb64d9453
-- title:
--   Hgt Denom: std denom
-- statement:
--   The Hgt Denom construction uses the std denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionLocal.lean#L20-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionLocal.lean#L20-L48

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_2a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.Doubling GlobalTheory.Doubling.HgtDenom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.Doubling.HgtDenom.std_denom {σ : E →ₐ[F] E} (hσ : IsCMExt F E σ) {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    (M : GL (Fin n) (Fv F v ⊗[F] E)) (hM : ∀ i j, M.1 i j ∈ intLoc F E v) :
    ‖Algebra.norm (Fv F v) M.1.det‖₊ ≤ 1 ∧ ∀ m : ℕ, ‖(m : Fv F v)‖₊ ≤ ‖Algebra.norm (Fv F v) M.1.det‖₊ →
      ∀ y : Fin n → Fv F v ⊗[F] E, (∀ i, y i ∈ intLoc F E v) → ∀ i, (m • ((M⁻¹).1 *ᵥ y)) i ∈ intLoc F E v := by sorry
