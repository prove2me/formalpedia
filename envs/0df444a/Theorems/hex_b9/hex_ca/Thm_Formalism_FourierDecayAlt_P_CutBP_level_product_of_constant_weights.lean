-- Prove2me | Theorems.hex_b9.hex_ca.Thm_Formalism_FourierDecayAlt_P_CutBP_level_product_of_constant_weights
-- name    : Formalism.FourierDecayAlt.P.CutBP.level_product_of_constant_weights
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:51:46.346566+00:00
-- url     : https://prove2.me/theorems/b9cac613-3b35-5e7b-905f-dff32d1e6fff
-- title:
--   Cut BP: level product of constant weights
-- statement:
--   The Cut BP construction uses the level product of constant weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLemB.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLemB.lean#L35-L52

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_41.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactCoefficientAppend
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ENNReal
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.level_product_of_constant_weights (k r : ℕ) (GG : ℝ) : ∀ (n : ℕ) (d : Fin n → ℂ) (b : ℕ),
    C.nAux k r GG (fun _ _ => 1) b (List.ofFn fun i => ((1 : ℕ), d i)) =
      ∏ i : Fin n, (if b + (i : ℕ) = r + 1 then GG ^ (k - 1)
        else ‖d i‖ ^ (2 * (C.Mlev k r (b + (i : ℕ)) - 2))) := by sorry
