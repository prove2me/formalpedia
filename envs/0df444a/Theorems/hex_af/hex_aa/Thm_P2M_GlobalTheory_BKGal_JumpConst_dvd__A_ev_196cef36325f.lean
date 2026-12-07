-- Prove2me | Theorems.hex_af.hex_aa.Thm_P2M_GlobalTheory_BKGal_JumpConst_dvd__A_ev_196cef36325f
-- name    : P2M_GlobalTheory_BKGal_JumpConst_dvd__A_ev_196cef36325f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:30.989665+00:00
-- url     : https://prove2.me/theorems/afaa9f56-3957-5ac8-93dc-22acaad208fc
-- title:
--   P2 M Global Theory BKGal Jump Const dvd  A ev 196cef36325f: P2 M Global Theory BKGal Jump Const dvd  A ev 196cef36325f
-- statement:
--   The P2 M Global Theory BKGal Jump Const dvd  A ev 196cef36325f construction uses the P2 M Global Theory BKGal Jump Const dvd  A ev 196cef36325f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDeRhamPlusActionConstantsGaloisComm.lean#L135-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDeRhamPlusActionConstantsGaloisComm.lean#L135-L136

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

theorem P2M_GlobalTheory_BKGal_JumpConst_dvd__A_ev_196cef36325f (g : GQ l) : ϖ.ev 1 (eis l 1 e) ∣ Per.σA g (ϖ.ev 1 (eis l 1 e)) := by sorry

alias «GlobalTheory».«BKGal».«JumpConst».«dvd_σA_ev» := P2M_GlobalTheory_BKGal_JumpConst_dvd__A_ev_196cef36325f
