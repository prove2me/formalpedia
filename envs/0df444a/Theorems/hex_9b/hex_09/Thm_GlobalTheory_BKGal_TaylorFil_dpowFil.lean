-- Prove2me | Theorems.hex_9b.hex_09.Thm_GlobalTheory_BKGal_TaylorFil_dpowFil
-- name    : GlobalTheory.BKGal.TaylorFil.dpowFil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:30:01.661929+00:00
-- url     : https://prove2.me/theorems/9b0907f3-0e04-505d-9019-0061e98dcee9
-- title:
--   Taylor Fil: dpow Fil
-- statement:
--   The Taylor Fil construction uses the dpow Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GalIBSubMemFilO.lean#L15-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GalIBSubMemFilO.lean#L15-L41

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulMemFilTOfZero
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JMemFilPOfApprox
import Definitions.hex_77.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisToBcrisMemFiltrationOfLadicApproxStatement
import Definitions.hex_7e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulDescPochhammerEulerEqEisensteinPowStatement
import Definitions.hex_6c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GalIBSubMemFilO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix GlobalTheory.BKGal.XiFil GlobalTheory.BKGal.TaylorFil
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.TaylorFil

theorem GlobalTheory.BKGal.TaylorFil.dpowFil : ∀ (l : ℕ) [Fact l.Prime] (C : GlobalTheory.MemLoc.Core l) (x : Per.Ainf l) (hx : Per.θ l x = 0) (n : ℕ), C.j (dpow x hx n) ∈ Per.FilP l n := by sorry
