-- Prove2me | Theorems.hex_94.hex_5e.Thm_GlobalTheory_TopSteps_admissibleUntwistedCharUnramified_of_residueRealisation
-- name    : GlobalTheory.TopSteps.admissibleUntwistedCharUnramified_of_residueRealisation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:42:29.806419+00:00
-- url     : https://prove2.me/theorems/945ebbf7-163d-5b93-8b41-75411a0d13d7
-- title:
--   Top Steps: admissible Untwisted Char Unramified of residue Realisation
-- statement:
--   The Top Steps construction uses the admissible Untwisted Char Unramified of residue Realisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleUntwistedCharUnramifiedOfResidueRealis.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleUntwistedCharUnramifiedOfResidueRealis.lean#L16-L29

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentOfIndepMod
import Definitions.hex_0e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClsEqHomModInertia
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSumsTwistsCharactersExpectedJumpsStatement
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
import Definitions.hex_0e.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleUntwistedCharUnramifiedOfResidueRealis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.TopSteps

theorem GlobalTheory.TopSteps.admissibleUntwistedCharUnramified_of_residueRealisation {l : ℕ} [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P)
    (hT : Nonempty (LocTied l P AI)) (hR : ∀ S : TopSit P, S.Real) :
    GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified.AdmChiOneUnramified P := by sorry
