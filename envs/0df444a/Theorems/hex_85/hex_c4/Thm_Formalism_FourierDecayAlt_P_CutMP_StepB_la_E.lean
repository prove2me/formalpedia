-- Prove2me | Theorems.hex_85.hex_c4.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_la_E
-- name    : Formalism.FourierDecayAlt.P.CutMP.StepB.la_E
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:21:32.113958+00:00
-- url     : https://prove2.me/theorems/85c47145-c101-5e72-abf5-2fd0b0f9a91e
-- title:
--   Step B: la E
-- statement:
--   The Step B construction uses the la E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepB.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepB.lean#L76-L78

import Definitions.hex_1f.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepBRules
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_dd.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtNormPow
import Definitions.hex_c8.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepB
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open scoped ContDiff
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)} (hD : IsOpen D)

theorem Formalism.FourierDecayAlt.P.CutMP.StepB.la_E (v₀ : VS k r 0 D E) {x : Mx k r} (hx : x ∈ Glev k r 0 ∩ D) (p q : Fin (2 * r + k + 1)) (X : SA E hD) :
    La hD v₀ x (EA hD p q * X) = EH k r p q (((X : Module.End ℂ (VS k r 0 D E)) v₀ : VS k r 0 D E) : Mx k r → E) x := by sorry
