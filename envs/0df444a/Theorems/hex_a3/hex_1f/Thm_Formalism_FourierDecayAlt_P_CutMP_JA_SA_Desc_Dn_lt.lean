-- Prove2me | Theorems.hex_a3.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_Desc_Dn_lt
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc.Dn_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:50:11.138405+00:00
-- url     : https://prove2.me/theorems/a31f20a8-beb1-53f5-ae3c-ecc156b77af2
-- title:
--   Desc: Dn lt
-- statement:
--   The Desc construction uses the Dn lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SelfAdjointDescentHolds.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SelfAdjointDescentHolds.lean#L34-L36

import Definitions.hex_4d.hex_58.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecDesc
import Definitions.hex_56.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SelfAdjointDescentHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc
open Formalism.FourierDecayAlt.P.Qx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc.Dn_lt (z z' : Fin (2 * r + k + 1) → ℂ) {i : ℕ} (h : i < r) :
    Dn z z' i = D0 k r ⟨i, h⟩ (Dn z z' (i + 1)) := by sorry
