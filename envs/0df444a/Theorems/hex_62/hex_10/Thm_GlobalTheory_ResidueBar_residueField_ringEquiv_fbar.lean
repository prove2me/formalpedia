-- Prove2me | Theorems.hex_62.hex_10.Thm_GlobalTheory_ResidueBar_residueField_ringEquiv_fbar
-- name    : GlobalTheory.ResidueBar.residueField_ringEquiv_fbar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:43:04.958568+00:00
-- url     : https://prove2.me/theorems/62104c47-ae36-5131-b517-547a87d3cfbb
-- title:
--   Residue Bar: residue Field ring Equiv fbar
-- statement:
--   The Residue Bar construction uses the residue Field ring Equiv fbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueFieldOverPlaceAlgClosure.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueFieldOverPlaceAlgClosure.lean#L10-L17

import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgClosedResidueField
import Definitions.hex_35.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldOverPlaceAlgClosure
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
open GlobalTheory GlobalTheory.ResidueBar

theorem GlobalTheory.ResidueBar.residueField_ringEquiv_fbar : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 E)), IsPlaceOver (F := E) A v → ∀ (g : ℕ) [Fact g.Prime], ((g : ℕ) : 𝓞 E) ∈ v.asIdeal → Nonempty (IsLocalRing.ResidueField A ≃+* Formalism.CyclotomicNorms.Fbar g) := by sorry
