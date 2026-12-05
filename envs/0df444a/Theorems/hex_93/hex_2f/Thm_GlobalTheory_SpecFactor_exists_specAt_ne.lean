-- Prove2me | Theorems.hex_93.hex_2f.Thm_GlobalTheory_SpecFactor_exists_specAt_ne
-- name    : GlobalTheory.SpecFactor.exists_specAt_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:57:57.345873+00:00
-- url     : https://prove2.me/theorems/932f62f1-3c92-599c-8aa5-ec0d22d842c4
-- title:
--   Spec Factor: exists spec At ne
-- statement:
--   The Spec Factor construction uses the exists spec At ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSpecialisationCoefficientSpaceToDualWeyl.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSpecialisationCoefficientSpaceToDualWeyl.lean#L26-L40

import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_af.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSpecialisationCoefficientSpaceToDualWeyl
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
open GlobalTheory GlobalTheory.SpecFactor
open MvPolynomial
variable {K : Type} [Field K] {ι : Type} [DecidableEq ι] {n : ℕ}

theorem GlobalTheory.SpecFactor.exists_specAt_ne [Infinite K] (τ₀ : ι) (w : Formalism.L2.DIV.Pol K ι n) (hw : w ≠ 0) :
    ∃ y, specAt τ₀ y w ≠ 0 := by sorry
