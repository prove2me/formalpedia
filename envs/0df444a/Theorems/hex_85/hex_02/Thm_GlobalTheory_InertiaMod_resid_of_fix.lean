-- Prove2me | Theorems.hex_85.hex_02.Thm_GlobalTheory_InertiaMod_resid_of_fix
-- name    : GlobalTheory.InertiaMod.resid_of_fix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:27:12.926902+00:00
-- url     : https://prove2.me/theorems/85021e51-9423-5a02-b550-44f08ce1f190
-- title:
--   Inertia Mod: resid of fix
-- statement:
--   The Inertia Mod construction uses the resid of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixingKunrMemInertiaModFieldInf.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixingKunrMemInertiaModFieldInf.lean#L26-L40

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_7b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemUnramifiedFieldOfMemMaxUnramifiedSupRootStatement
import Definitions.hex_65.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixingKunrMemInertiaModFieldInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.InertiaMod
open scoped Pointwise
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.InertiaMod.resid_of_fix (n : GQ l) (hn : ∀ x ∈ MaximalUnramifiedExtension l, n x = x) :
    ∀ x : Om l, ‖x‖ ≤ 1 → ‖n x - x‖ < 1 := by sorry
