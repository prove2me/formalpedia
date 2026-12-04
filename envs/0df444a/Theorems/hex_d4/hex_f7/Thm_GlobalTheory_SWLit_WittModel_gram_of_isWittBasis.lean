-- Prove2me | Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SWLit_WittModel_gram_of_isWittBasis
-- name    : GlobalTheory.SWLit.WittModel.gram_of_isWittBasis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:24:20.052889+00:00
-- url     : https://prove2.me/theorems/d4f72861-f5e9-5ae4-82f4-51c44f5c1e55
-- title:
--   Witt Model: gram of is Witt Basis
-- statement:
--   The Witt Model construction uses the gram of is Witt Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GramOfIsWittBasis.lean#L24-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GramOfIsWittBasis.lean#L24-L51

import Mathlib
import Definitions.hex_22.hex_db.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicWitt_981ed1485b636a38
import Definitions.hex_89.hex_7f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GramOfIsWittBasis_5c6d7892aa1717e7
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWLit
open GlobalTheory GlobalTheory.SWLit GlobalTheory.SWLit.WittModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
omit [NumberField F] [NumberField E]

theorem GlobalTheory.SWLit.WittModel.gram_of_isWittBasis (hσ : ∀ x, σ (σ x) = x) {J : Matrix (Fin n) (Fin n) E} {l : E} (hl : l ≠ 0)
    (hJ : ∀ i j, σ ((l⁻¹ • J) j i) = -(l⁻¹ • J) i j) {T : GL (Fin (n + n)) E} (h : IsWittBasis σ J l T) :
    T.1ᵀ * (l⁻¹ • dblGram finSumFinEquiv J) * T.1.map σ = blk 0 1 (-1) 0 := by sorry
