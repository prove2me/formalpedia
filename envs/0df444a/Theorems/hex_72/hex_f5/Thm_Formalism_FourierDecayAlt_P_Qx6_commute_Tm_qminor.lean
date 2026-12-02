-- Prove2me | Theorems.hex_72.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx6_commute_Tm_qminor
-- name    : Formalism.FourierDecayAlt.P.Qx6.commute_Tm_qminor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:31:50.744808+00:00
-- url     : https://prove2.me/theorems/72f54f87-08cb-58b1-a3ae-1b9388dbf6d1
-- title:
--   Qx6: commute Tm qminor
-- statement:
--   The Qx6 construction uses the commute Tm qminor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L272-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L272-L274

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A)
variable {E}

theorem Formalism.FourierDecayAlt.P.Qx6.commute_Tm_qminor (hE : GlRel E) (u w : ℂ) {p : Fin n} {t : ℕ} {a b : Fin t → Fin n}
    (ha : ∀ i, a i ≠ p) (hb : ∀ j, b j ≠ p) : Commute (Tm E u p p) (qminor E a b w) := by sorry
