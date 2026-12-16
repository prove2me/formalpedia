-- Prove2me | Theorems.hex_4b.hex_2d.Thm_GlobalTheory_LowKMultOne_map_eq_zero_of_disjoint
-- name    : GlobalTheory.LowKMultOne.map_eq_zero_of_disjoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:18:54.538263+00:00
-- url     : https://prove2.me/theorems/4b2d31e6-49d0-5bc5-8e05-2f00ea7d8ecf
-- title:
--   Low KMult One: map eq zero of disjoint
-- statement:
--   The Low KMult One construction uses the map eq zero of disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedLowPartKEquivariant.lean#L20-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedLowPartKEquivariant.lean#L20-L58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartFiniteDimensionalStatement
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_40.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDegreeKEquivariantStatement
import Definitions.hex_83.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLowPartKEquivariant
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LowKMultOne

theorem GlobalTheory.LowKMultOne.map_eq_zero_of_disjoint : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
      ∀ S : R.Pi →ₗ[ℂ] R.Pi, KEqOn B G.M om R.p (lowPartInf B G.M R.p) S → ∀ N : Submodule ℂ R.Pi,
        (∀ k ∈ KInf σ G.W B.emb, ∀ f ∈ G.M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin a × Fin (a + a')),
          Acts (evI F) (om (1, k)) f f₁ → R.p f ∈ N → R.p f₁ ∈ N) →
        lowPartInf B G.M R.p ⊓ N = ⊥ → (∀ x ∈ lowPartInf B G.M R.p, S x ∈ N) → ∀ x ∈ lowPartInf B G.M R.p, S x = 0 := by sorry
