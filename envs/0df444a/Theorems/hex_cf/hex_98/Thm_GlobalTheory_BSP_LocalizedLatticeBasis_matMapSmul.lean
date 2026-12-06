-- Prove2me | Theorems.hex_cf.hex_98.Thm_GlobalTheory_BSP_LocalizedLatticeBasis_matMapSmul
-- name    : GlobalTheory.BSP.LocalizedLatticeBasis.matMapSmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:14:04.28422+00:00
-- url     : https://prove2.me/theorems/cf989558-8e59-5606-a26d-351d4264f608
-- title:
--   Localized Lattice Basis: mat Map Smul
-- statement:
--   The Localized Lattice Basis construction uses the mat Map Smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinEisensteinLatticeBasis.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinEisensteinLatticeBasis.lean#L109-L111

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrincipalIdealRingWittPowerSeriesAwayPrimeStatement
import Definitions.hex_2f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinEisensteinLatticeBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LocalizedLatticeBasis

theorem GlobalTheory.BSP.LocalizedLatticeBasis.matMapSmul {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) {α β : Type} (s : S) (M : Matrix α β S) :
    (s • M).map f = f s • M.map f := by sorry
