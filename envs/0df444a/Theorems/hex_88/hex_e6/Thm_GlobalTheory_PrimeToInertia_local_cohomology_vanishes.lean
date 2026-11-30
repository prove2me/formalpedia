-- Prove2me | Theorems.hex_88.hex_e6.Thm_GlobalTheory_PrimeToInertia_local_cohomology_vanishes
-- name    : GlobalTheory.PrimeToInertia.local_cohomology_vanishes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:21:07.799178+00:00
-- url     : https://prove2.me/theorems/88e63357-771d-433b-8b83-e3fccdc750c0
-- title:
--   Prime To Inertia: local cohomology vanishes
-- statement:
--   The Prime To Inertia construction uses the local cohomology vanishes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L439-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L439-L462

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_4f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCohomologyVanishesOfPrimeToLNormalNoInStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.PrimeToInertia
open GlobalTheory.TameInertiaGen

theorem GlobalTheory.PrimeToInertia.local_cohomology_vanishes : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X) (i : X.Tw) (s : X.Sig i), GalHyp bkP i s → ∀ v ∈ Spl (X := X) i, ∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Algebra (X.O0 i) Λ] [IsLocalHom (algebraMap (X.O0 i) Λ)] (κ : GE N →* Λˣ), IsOpen (κ.ker : Set (GE N)) → (∀ g, ∃ n, κ g ^ (X.l i ^ n) = 1) → ∀ (B : Type) [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B], (∀ b : B, ∃ n, ∀ x ∈ IsLocalRing.maximalIdeal Λ ^ n, x • b = 0) → ∀ ρ : GE N →* GL (Fin D.R.r) (X.O0 i), (ρ = Tgl i s ∨ ∀ g, (ρ g : Matrix _ _ (X.O0 i)) = Tdual i s g) → H0 ((repOn ρ κ B).comp (DecV N v).subtype) = ⊥ ∧ Subsingleton (H1 ((repOn ρ κ B).comp (DecV N v).subtype)) ∧ Subsingleton (H2 ((repOn ρ κ B).comp (DecV N v).subtype)) := by sorry
