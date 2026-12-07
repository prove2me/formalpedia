-- Prove2me | Theorems.hex_63.hex_44.Thm_GlobalTheory_BKGal_JumpConst_dvd_mu
-- name    : GlobalTheory.BKGal.JumpConst.dvd_mu
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:00.264418+00:00
-- url     : https://prove2.me/theorems/6344f614-8ee1-52f4-9878-6874c844062b
-- title:
--   Jump Const: dvd mu
-- statement:
--   The Jump Const construction uses the dvd mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDeRhamPlusActionConstantsGaloisComm.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDeRhamPlusActionConstantsGaloisComm.lean#L138-L140

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_16.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionConstantsGaloisComm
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
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpConst
variable {l : ℕ} [hl : Fact l.Prime]
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
variable {O}
variable {O : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {e : ℕ} [NeZero e] (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  [NormedAlgebra ℚ_[l] K] [CompleteSpace K] (ϖ : PiSys l e)

theorem GlobalTheory.BKGal.JumpConst.dvd_mu {g : GQ l} (hg : g (ϖ.seq 0) = ϖ.seq 0) : ϖ.ev 1 (eis l 1 e) ∣ ϖ.mu g := by sorry
