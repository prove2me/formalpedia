-- Prove2me | Theorems.hex_80.hex_35.Thm_GlobalTheory_SpecFactor_eval_specAt
-- name    : GlobalTheory.SpecFactor.eval_specAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:58:57.604387+00:00
-- url     : https://prove2.me/theorems/8035b700-55fb-5667-8249-9ac3a91889e9
-- title:
--   Spec Factor: eval spec At
-- statement:
--   The Spec Factor construction uses the eval spec At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSpecialisationCoefficientSpaceToDualWeyl.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSpecialisationCoefficientSpaceToDualWeyl.lean#L15-L24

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

theorem GlobalTheory.SpecFactor.eval_specAt (τ₀ : ι) (y : ι × Fin n × Fin n → K) (z : Fin n × Fin n → K) (w : Formalism.L2.DIV.Pol K ι n) :
    MvPolynomial.eval z (specAt τ₀ y w) =
      MvPolynomial.eval (fun v => if v.1 = τ₀ then z v.2 else y v) w := by sorry
