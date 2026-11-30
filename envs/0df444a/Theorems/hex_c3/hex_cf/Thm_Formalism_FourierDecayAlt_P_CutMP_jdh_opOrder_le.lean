-- Prove2me | Theorems.hex_c3.hex_cf.Thm_Formalism_FourierDecayAlt_P_CutMP_jdh_opOrder_le
-- name    : Formalism.FourierDecayAlt.P.CutMP.jdh_opOrder_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T06:23:59.379957+00:00
-- url     : https://prove2.me/theorems/c3cfe893-35f8-5be5-b2dd-480d25af089e
-- title:
--   Cut MP: jdh op Order le
-- statement:
--   The Cut MP construction uses the jdh op Order le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatPolyOK.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatPolyOK.lean#L20-L28

import Definitions.hex_45.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpA
import Definitions.hex_c4.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZinvBound
import Definitions.hex_64.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatPolyOK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open scoped ContDiff
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.jdh_opOrder_le {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (o : ℕ) (Θ : B.DiffOp k r Wp Wq)
    (h : ∀ Tm ∈ Θ, Tm.word.length ≤ o) : B.opOrder Θ ≤ o := by sorry
