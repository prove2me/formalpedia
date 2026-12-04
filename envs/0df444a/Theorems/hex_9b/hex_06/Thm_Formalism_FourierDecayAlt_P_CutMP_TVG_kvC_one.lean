-- Prove2me | Theorems.hex_9b.hex_06.Thm_Formalism_FourierDecayAlt_P_CutMP_TVG_kvC_one
-- name    : Formalism.FourierDecayAlt.P.CutMP.TVG.kvC_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:23:59.427532+00:00
-- url     : https://prove2.me/theorems/9b06be32-e242-537c-8d1c-a7f5ae8e1025
-- title:
--   TVG: kv C one
-- statement:
--   The TVG construction uses the kv C one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVGrp.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVGrp.lean#L52-L59

import Definitions.hex_ee.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVGrpCut
import Definitions.hex_de.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TVG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {r : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem Formalism.FourierDecayAlt.P.CutMP.TVG.kvC_one (w : ℂ) (f : (Fin r → ℂ) → X) (hr : 1 ≤ r) (c : Fin r → ℂ) :
    kvC r w 1 f c = w • f c - pbOp ⟨r - 1, by omega⟩ f c := by sorry
