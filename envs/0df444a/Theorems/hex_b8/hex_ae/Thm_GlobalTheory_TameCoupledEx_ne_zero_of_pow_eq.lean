-- Prove2me | Theorems.hex_b8.hex_ae.Thm_GlobalTheory_TameCoupledEx_ne_zero_of_pow_eq
-- name    : GlobalTheory.TameCoupledEx.ne_zero_of_pow_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:45:19.741952+00:00
-- url     : https://prove2.me/theorems/b8ae086f-b78c-5556-80e0-4d89149bea01
-- title:
--   Tame Coupled Ex: ne zero of pow eq
-- statement:
--   The Tame Coupled Ex construction uses the ne zero of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSubOneLtOfRed.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSubOneLtOfRed.lean#L55-L58

import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_af.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSubOneLtOfRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC Formalism.L2.NC NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting
noncomputable section
open GlobalTheory GlobalTheory.TameCoupledEx
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable [CharZero Ω]
omit [NumberField E]

theorem GlobalTheory.TameCoupledEx.ne_zero_of_pow_eq {g N : ℕ} (hgp : g.Prime) (hN : 0 < N) {y : Ω} (hy : y ^ N = ((g : ℕ) : Ω)) : y ≠ 0 := by sorry
