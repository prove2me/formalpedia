-- Prove2me | Theorems.hex_8c.hex_d1.Thm_GlobalTheory_CompanionTheory_SwFinM_image_eq_preimage
-- name    : GlobalTheory.CompanionTheory.SwFinM.image_eq_preimage
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T07:01:30.122579+00:00
-- url     : https://prove2.me/theorems/8cd1dc30-8549-5f9f-a0c2-5ce8f9d61b00
-- title:
--   Sw Fin M: image eq preimage
-- statement:
--   The Sw Fin M construction uses the image eq preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/FockLatticeHeights/LatticeNormMatrixConj.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/FockLatticeHeights/LatticeNormMatrixConj.lean#L31-L41

import Definitions.hex_04.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SchrodingerMatching_PsiPlaces
import Definitions.hex_18.hex_b9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_LatticeNormMatrixConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory
open scoped Matrix ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwFinM
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [LocallyCompactSpace R]
  [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SwFinM.image_eq_preimage (A Ai : Matrix (Fin n) (Fin n) R) (h1 : A * Ai = 1) (h2 : Ai * A = 1) (S : Set (Fin n → R)) :
    (fun x => A *ᵥ x) '' S = (fun x => Ai *ᵥ x) ⁻¹' S := by sorry
