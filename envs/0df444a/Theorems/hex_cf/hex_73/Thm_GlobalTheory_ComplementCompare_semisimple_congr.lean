-- Prove2me | Theorems.hex_cf.hex_73.Thm_GlobalTheory_ComplementCompare_semisimple_congr
-- name    : GlobalTheory.ComplementCompare.semisimple_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:30:50.90863+00:00
-- url     : https://prove2.me/theorems/cf73d07a-6680-4f2e-9579-433fdf464e50
-- title:
--   Complement Compare: semisimple congr
-- statement:
--   The Complement Compare construction uses the semisimple congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/T2SpaceCoefficientRing.lean#L18-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/T2SpaceCoefficientRing.lean#L18-L48

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationOverSumChar
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_e6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLinearEquivOfCharpolyEq
import Definitions.hex_bd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceCoefficientRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ComplementCompare
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions.N ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke
variable {k Γ : Type} [Field k] [Group Γ]

theorem GlobalTheory.ComplementCompare.semisimple_congr {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k Γ V} {σ : Representation k Γ W} (e : V ≃ₗ[k] W)
    (he : ∀ g v, e (ρ g v) = σ g (e v)) :
    ρ.IsSemisimpleRepresentation ↔ σ.IsSemisimpleRepresentation := by sorry
