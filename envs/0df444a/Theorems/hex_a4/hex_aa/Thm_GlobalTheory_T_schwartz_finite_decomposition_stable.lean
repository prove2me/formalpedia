-- Prove2me | Theorems.hex_a4.hex_aa.Thm_GlobalTheory_T_schwartz_finite_decomposition_stable
-- name    : GlobalTheory.T.schwartz_finite_decomposition_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:32:00.700136+00:00
-- url     : https://prove2.me/theorems/a4aacdd7-f0e4-5d1d-bd0a-29a05fd566c2
-- title:
--   T: schwartz finite decomposition stable
-- statement:
--   The T construction uses the schwartz finite decomposition stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFiniteDecompositionStableStatement.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFiniteDecompositionStableStatement.lean#L13-L19

import Mathlib
import Definitions.hex_53.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteDecompositionStable
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteDecompositionStableStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_finite_decomposition_stable : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ K : Subgroup (UA σ G.V.J), IsStab B K →
    ∀ Ψ ∈ schA F (Fin a × Fin (a + a')),
      ∃ (n : ℕ) (g : Fin n → (Fin a × Fin (a + a') → FiniteAdeleRing (𝓞 F) F) → ℂ) (S : Set (SInf F (Fin a × Fin (a + a'))))
        (f : K → Fin n → SInf F (Fin a × Fin (a + a'))), (∀ i, g i ∈ SB (Fin a × Fin (a + a') → FiniteAdeleRing (𝓞 F) F)) ∧
        IsCompact S ∧ (∀ k i, f k i ∈ S) ∧ ∀ k : K, om (k.1, 1) Ψ = ∑ i, pureA F (f k i) (g i) := by sorry
