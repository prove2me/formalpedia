-- Prove2me | Theorems.hex_c2.hex_99.Thm_GlobalTheory_Cohom_exists_finite_projective_complex_cechLB
-- name    : GlobalTheory.Cohom.exists_finite_projective_complex_cechLB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:06:58.417798+00:00
-- url     : https://prove2.me/theorems/c299f80e-2ae1-49d5-b353-31b81788a30a
-- title:
--   Cohom: exists finite projective complex cech LB
-- statement:
--   The Cohom construction uses the exists finite projective complex cech LB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsFiniteProjectiveCechComplexLineBundle.lean#L19-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsFiniteProjectiveCechComplexLineBundle.lean#L19-L43

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_1b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsDehomogenisationTwistedChart
import Definitions.hex_4a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsTwistedSectionsCubeBijective
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CstSmoothAndFlat
import Definitions.hex_ee.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SecOnFinitePresentationProjective
import Definitions.hex_fa.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_DehomogenisingCompOfSaturating
import Definitions.hex_aa.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexOfNoetherianModel
import Definitions.hex_c8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveCechComplexLineBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.Cohom

theorem GlobalTheory.Cohom.exists_finite_projective_complex_cechLB : ∀ (R : Type) [CommRing R] (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of R)) (H : LB Y) (m : ℕ) (s : Fin (m + 1) → LB.Sec H) (M : LB Y), H.IsLB → M.IsLB → VeryAmpleBy f H s → Smooth f → ∃ (K : CochainComplex (ModuleCat.{0} R) ℕ) (φ : K ⟶ cechLB f M (fun i => nonzeroLocus (s i))), (∀ p, Module.Finite R (K.X p) ∧ Module.Projective R (K.X p)) ∧ ∀ (R' : Type) [CommRing R'] [Algebra R R'], QuasiIso (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap R R')).mapHomologicalComplex _).map φ) := by sorry
