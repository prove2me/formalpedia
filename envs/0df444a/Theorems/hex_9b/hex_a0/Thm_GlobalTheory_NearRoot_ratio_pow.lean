-- Prove2me | Theorems.hex_9b.hex_a0.Thm_GlobalTheory_NearRoot_ratio_pow
-- name    : GlobalTheory.NearRoot.ratio_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:17:22.021652+00:00
-- url     : https://prove2.me/theorems/9ba0b25c-9032-58d3-a59a-ccd1cde3373e
-- title:
--   Near Root: ratio pow
-- statement:
--   The Near Root construction uses the ratio pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaFixingKummerRootMovesLess.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaFixingKummerRootMovesLess.lean#L19-L23

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCyclic
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFixingKummerRootMovesLess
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
open GlobalTheory.TameInertiaCyclic GlobalTheory.MemLoc.FrobLaws
noncomputable section
open GlobalTheory GlobalTheory.NearRoot
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.NearRoot.ratio_pow (g : GQ l) (x : Om l) (n : ℕ) :
    GlobalTheory.TameInertiaCyclic.ratio g (x ^ n) = GlobalTheory.TameInertiaCyclic.ratio g x ^ n := by sorry
