-- Prove2me | Theorems.hex_54.hex_f0.Thm_GlobalTheory_AutUnr_exists_fixed_of_mem_biSup
-- name    : GlobalTheory.AutUnr.exists_fixed_of_mem_biSup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:43:00.876225+00:00
-- url     : https://prove2.me/theorems/54f0cc18-c63c-5da8-864d-4adcbd806e3a
-- title:
--   Aut Unr: exists fixed of mem bi Sup
-- statement:
--   The Aut Unr construction uses the exists fixed of mem bi Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaloisFamilyIrreducible.lean#L12-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaloisFamilyIrreducible.lean#L12-L60

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Definitions.hex_62.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.AutUnr
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.AutUnr.exists_fixed_of_mem_biSup (ρ : Representation ℂ (GQ L n) W) (K : Set (GAf L n))
    (t : Finset (Submodule ℂ (GAf L n → W))) :
    (∀ S ∈ t, NG.IsIrrRep ρ S) → ∀ f ∈ ⨆ S ∈ t, S, f ≠ 0 → (∀ κ ∈ K, NG.rt L n κ f = f) →
      ∃ S ∈ t, ∃ g ∈ S, g ≠ 0 ∧ ∀ κ ∈ K, NG.rt L n κ g = g := by sorry
