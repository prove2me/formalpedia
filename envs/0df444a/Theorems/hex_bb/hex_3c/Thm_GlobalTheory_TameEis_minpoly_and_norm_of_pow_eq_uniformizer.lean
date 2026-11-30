-- Prove2me | Theorems.hex_bb.hex_3c.Thm_GlobalTheory_TameEis_minpoly_and_norm_of_pow_eq_uniformizer
-- name    : GlobalTheory.TameEis.minpoly_and_norm_of_pow_eq_uniformizer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:35:13.943048+00:00
-- url     : https://prove2.me/theorems/bb3c9ab9-0dfe-43dd-97db-bf0088443b0c
-- title:
--   Tame Eis: minpoly and norm of pow eq uniformizer
-- statement:
--   The Tame Eis construction uses the minpoly and norm of pow eq uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinpolyAndNormOfPowEqUniformizer.lean#L17-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinpolyAndNormOfPowEqUniformizer.lean#L17-L56

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_75.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinpolyAndNormOfPowEqUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.TameEis
open Polynomial

theorem GlobalTheory.TameEis.minpoly_and_norm_of_pow_eq_uniformizer : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] (v : HeightOneSpectrum (𝓞 E)) (ϖ : 𝓞 E),
    ϖ ∈ v.asIdeal → ϖ ∉ v.asIdeal ^ 2 → ∀ π : Ω, π ^ (normV v - 1) = algebraMap E Ω (ϖ : E) →
      minpoly E π = Polynomial.X ^ (normV v - 1) - Polynomial.C (ϖ : E) ∧
      Algebra.norm E (IntermediateField.AdjoinSimple.gen E π) = (-1) ^ normV v * (ϖ : E) := by sorry
