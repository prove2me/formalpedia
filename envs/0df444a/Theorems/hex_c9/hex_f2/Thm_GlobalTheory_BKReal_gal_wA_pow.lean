-- Prove2me | Theorems.hex_c9.hex_f2.Thm_GlobalTheory_BKReal_gal_wA_pow
-- name    : GlobalTheory.BKReal.gal_wA_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:17:45.873006+00:00
-- url     : https://prove2.me/theorems/c9f25e13-71d3-5281-a6c9-dff21dbe51b9
-- title:
--   BKReal: gal w A pow
-- statement:
--   The BKReal construction uses the gal w A pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisActionCyclotomicPower.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisActionCyclotomicPower.lean#L36-L44

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomEqPowFrob
import Definitions.hex_bd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisActionCyclotomicPower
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
open GlobalTheory GlobalTheory.BKReal
variable (l : ℕ) [hl : Fact l.Prime] (a : ℕ) [NeZero a]

theorem GlobalTheory.BKReal.gal_wA_pow (g : GQ l) :
    ∃ s : ZMod a, ∀ w : Wq l a, Per.σA g (wA l a w) = wA l a ((sigma l a ^ s.val) w) := by sorry
