-- Prove2me | Theorems.hex_79.hex_d5.Thm_Formalism_FourierDecayAlt_P5_HerB_exists_fderiv_chi_bound
-- name    : Formalism.FourierDecayAlt.P5.HerB.exists_fderiv_chi_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:04:08.819218+00:00
-- url     : https://prove2.me/theorems/79d50385-289c-51a2-a9b9-ef773b896de6
-- title:
--   Her B: exists fderiv chi bound
-- statement:
--   The Her B construction uses the exists fderiv chi bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsFderivChiBound.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsFderivChiBound.lean#L59-L63

import Definitions.hex_ab.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntUv
import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P5.HerB.exists_fderiv_chi_bound : ∃ C : ℝ, ∀ w, ‖fderiv ℝ chi w‖ ≤ C := by sorry
