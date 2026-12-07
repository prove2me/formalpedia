-- Prove2me | Theorems.hex_96.hex_98.Thm_P2M_GlobalTheory_T_eq_xi_red_of_conn_eq_zero__b7a7870f7b45
-- name    : P2M_GlobalTheory_T_eq_xi_red_of_conn_eq_zero__b7a7870f7b45
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:27.210053+00:00
-- url     : https://prove2.me/theorems/96980225-41ad-5d11-bb24-9db76a06fd81
-- title:
--   P2 M Global Theory T eq xi red of conn eq zero  b7a7870f7b45: P2 M Global Theory T eq xi red of conn eq zero  b7a7870f7b45
-- statement:
--   The P2 M Global Theory T eq xi red of conn eq zero  b7a7870f7b45 construction uses the P2 M Global Theory T eq xi red of conn eq zero  b7a7870f7b45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HorizEqXiRedStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HorizEqXiRedStatement.lean#L10-L11

import Mathlib
import Definitions.hex_92.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HorizEqXiRed
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HorizEqXiRedStatement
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
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_eq_xi_red_of_conn_eq_zero__b7a7870f7b45 : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] (P : PhiMod O K l e a ι) (v : Vec K a ι), P.conn v = 0 → v = P.xi (red v) := by sorry

alias «GlobalTheory».«T».«eq_xi_red_of_conn_eq_zero'» := P2M_GlobalTheory_T_eq_xi_red_of_conn_eq_zero__b7a7870f7b45
