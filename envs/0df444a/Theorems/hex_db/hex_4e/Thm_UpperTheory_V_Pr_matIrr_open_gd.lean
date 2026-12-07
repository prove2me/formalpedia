-- Prove2me | Theorems.hex_db.hex_4e.Thm_UpperTheory_V_Pr_matIrr_open_gd
-- name    : UpperTheory.V.Pr.matIrr_open_gd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:28.847689+00:00
-- url     : https://prove2.me/theorems/db4e0ac0-af59-55b4-b5bb-e119de23a7f4
-- title:
--   Pr: mat Irr open gd
-- statement:
--   The Pr construction uses the mat Irr open gd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/MatIrrOpenGd.lean#L342-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/MatIrrOpenGd.lean#L342-L382

import Definitions.hex_3e.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RatTorsionFree
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_15.hex_e0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SingleMemSubmodule
import Definitions.hex_ef.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_MatIrrOpenGd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V

theorem UpperTheory.V.Pr.matIrr_open_gd :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) (g₁ : G ℚ Ω), D.Marked g₁ →
    ∀ (B : ValuationSubring Ω), B.valuation (l : Ω) < 1 → ∀ (A : Subalgebra c.O (PadicAlgCl l)) [IsDiscreteValuationRing A] [Module.Finite c.O A] (r : G ℚ Ω →* GG 3 A), OrdPt l D.η D.Ψ D.cc g₁ B r → TypeI D.η (UnitaryThreeInertia.push A.val r) →
      ∀ V : Subgroup (G ℚ Ω), IsOpen (V : Set (G ℚ Ω)) → V ≤ D.η.ker → MatIrr V (mats (UnitaryThreeInertia.push A.val r)) := by sorry
