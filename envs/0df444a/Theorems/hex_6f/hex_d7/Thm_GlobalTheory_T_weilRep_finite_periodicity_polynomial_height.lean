-- Prove2me | Theorems.hex_6f.hex_d7.Thm_GlobalTheory_T_weilRep_finite_periodicity_polynomial_height
-- name    : GlobalTheory.T.weilRep_finite_periodicity_polynomial_height
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:23:28.274328+00:00
-- url     : https://prove2.me/theorems/6fd7d2e5-1c61-5d9c-b597-3ae1b1f13d57
-- title:
--   T: weil Rep finite periodicity polynomial height
-- statement:
--   The T construction uses the weil Rep finite periodicity polynomial height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepFinitePeriodicityPolynomialHeightStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepFinitePeriodicityPolynomialHeightStatement.lean#L13-L14

import Mathlib
import Definitions.hex_9d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepFinitePeriodicityPolynomialHeight
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_18.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepFinitePeriodicityPolynomialHeightStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory.ArchDecay
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weilRep_finite_periodicity_polynomial_height : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ Φ ∈ schA F (Fin n × Fin d), ∃ (C : ℝ) (k : ℕ), ∀ g h, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ C * ((ht g : ℝ) * ht h) ^ k ∧ Per F m (om (g, h) Φ) := by sorry
