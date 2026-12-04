-- Prove2me | Theorems.hex_c6.hex_58.Thm_GlobalTheory_PMon_DRvec_kd_q
-- name    : GlobalTheory.PMon.DRvec.kd_q
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:19:52.013669+00:00
-- url     : https://prove2.me/theorems/c6581e0d-759b-54dd-8d3d-b6c086888914
-- title:
--   DRvec: kd q
-- statement:
--   The DRvec construction uses the kd q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamTrivialRationalCocycleRestrictionScalars.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamTrivialRationalCocycleRestrictionScalars.lean#L19-L22

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_05.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToMatrixRepOf
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamTrivialRationalCocycleRestrictionScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.DRvec

theorem GlobalTheory.PMon.DRvec.kd_q {l : ℕ} [Fact l.Prime] (P : LocPrime l) (q : ℚ_[l]) :
    kd P (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) q) = algebraMap ℚ_[l] P.R.BdR q := by sorry
