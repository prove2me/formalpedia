-- Prove2me | Theorems.hex_4d.hex_ed.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_qminor_transl
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.qminor_transl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:59:51.640546+00:00
-- url     : https://prove2.me/theorems/4ded5a8b-22dd-5f55-9c24-70c58943a67e
-- title:
--   Partial Bessel Properness: qminor transl
-- statement:
--   The Partial Bessel Properness construction uses the qminor transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L441-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L441-L446

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.CapelliWordSumExpansion

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.qminor_transl {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : B.Mat k n) {t : ℕ}
    (a b : Fin t → Fin (2 * n + k + 1)) (u : ℂ) (Ψ : B.Mat k n → E) (g : B.Mat k n) :
    qminorOp (EabH (Hpk k n)) a b u (fun g' => Ψ (s * g')) g = qminorOp (EabH (Hpk k n)) a b u Ψ (s * g) := by sorry
