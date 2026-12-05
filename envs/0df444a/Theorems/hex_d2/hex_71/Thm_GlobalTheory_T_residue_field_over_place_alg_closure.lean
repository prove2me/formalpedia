-- Prove2me | Theorems.hex_d2.hex_71.Thm_GlobalTheory_T_residue_field_over_place_alg_closure
-- name    : GlobalTheory.T.residue_field_over_place_alg_closure
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:35:21.694864+00:00
-- url     : https://prove2.me/theorems/d2718f22-d25f-5aca-a16b-9a5f351270a8
-- title:
--   T: residue field over place alg closure
-- statement:
--   The T construction uses the residue field over place alg closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueFieldOverPlaceAlgClosureStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueFieldOverPlaceAlgClosureStatement.lean#L7-L8

import Mathlib
import Definitions.hex_35.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldOverPlaceAlgClosure
import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_ec.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldOverPlaceAlgClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC Formalism.L2.NC NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.residue_field_over_place_alg_closure : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 E)), IsPlaceOver (F := E) A v → ∀ (g : ℕ) [Fact g.Prime], ((g : ℕ) : 𝓞 E) ∈ v.asIdeal → Nonempty (IsLocalRing.ResidueField A ≃+* Formalism.CyclotomicNorms.Fbar g) := by sorry
