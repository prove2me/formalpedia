-- Prove2me | Theorems.hex_d7.hex_cd.Thm_GlobalTheory_UnitaryDense_clear_denom
-- name    : GlobalTheory.UnitaryDense.clear_denom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:37.982484+00:00
-- url     : https://prove2.me/theorems/d7cd6158-8fcc-5a6b-847c-b3c80c037d64
-- title:
--   Unitary Dense: clear denom
-- statement:
--   The Unitary Dense construction uses the clear denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ZariskiDenseRationalPointsDefiniteUnitaryCharZer.lean#L99-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ZariskiDenseRationalPointsDefiniteUnitaryCharZer.lean#L99-L114

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CayleyTransformMemRationalUnitaryGroup
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinBasisCoeffsEmbeddingsEvalStatement
import Definitions.hex_aa.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormOneCmFieldDetOneAddNeZeroCharZeroStatement
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ZariskiDenseRationalPointsDefiniteUnitaryCharZer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryDense

theorem GlobalTheory.UnitaryDense.clear_denom : ∀ {V W K : Type} [Field K] (g : MvPolynomial V K) (f : W → MvPolynomial V K) (P : MvPolynomial W K), ∃ (q : MvPolynomial V K) (k : ℕ), ∀ x : V → K, MvPolynomial.eval x g ≠ 0 → MvPolynomial.eval (fun w => MvPolynomial.eval x (f w) / MvPolynomial.eval x g) P * (MvPolynomial.eval x g) ^ k = MvPolynomial.eval x q := by sorry
