-- Prove2me | Theorems.hex_6b.hex_c1.Thm_Formalism_FourierDecayAlt_P_CutMP_CapInv_post_qm
-- name    : Formalism.FourierDecayAlt.P.CutMP.CapInv.post_qm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:51:56.228249+00:00
-- url     : https://prove2.me/theorems/6bc12642-e839-5459-b2b0-4317df02c12a
-- title:
--   Cap Inv: post qm
-- statement:
--   The Cap Inv construction uses the post qm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAInv.lean#L280-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAInv.lean#L280-L289

import Definitions.hex_2b.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAGrp
import Definitions.hex_0c.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapAdInv
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_25.hex_0b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AAInvTrans
import Definitions.hex_40.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapInv
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JFxB Formalism.FourierDecayAlt.P.JFxE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.CapInv.post_qm (L : E →L[ℂ] E) (F : Mat k r → E) {t : ℕ} (hF : CkOn ((t : ℕ) : ℕ∞) (GV k r) F)
    (a b : Fin t → Fin (2 * r + k + 1)) (u : ℂ) {g : Mat k r} (hg : g ∈ GV k r) :
    qminorOp (EabH (Hpk k r)) a b u (fun x => L (F x)) g = L (qminorOp (EabH (Hpk k r)) a b u F g) := by sorry
