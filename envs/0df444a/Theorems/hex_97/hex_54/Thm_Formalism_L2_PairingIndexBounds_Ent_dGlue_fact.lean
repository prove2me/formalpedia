-- Prove2me | Theorems.hex_97.hex_54.Thm_Formalism_L2_PairingIndexBounds_Ent_dGlue_fact
-- name    : Formalism.L2.PairingIndexBounds.Ent.dGlue_fact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:06.093833+00:00
-- url     : https://prove2.me/theorems/9754935d-546b-5248-b005-5d2e5e8fb989
-- title:
--   Ent: d Glue fact
-- statement:
--   The Ent construction uses the d Glue fact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/CoefficientProductHolds.lean#L34-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/CoefficientProductHolds.lean#L34-L60

import Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.L2.G.Model.TS
variable {R B σ τ : Type*} [CommRing R] [Fintype B]

theorem Formalism.L2.PairingIndexBounds.Ent.dGlue_fact (em : B → σ → τ) (hem : Function.Injective fun x : B × σ => em x.1 x.2)
    (p : B → σ →₀ ℕ) :
    ∏ x ∈ (dGlue em p).support, (dGlue em p x).factorial = ∏ b, ∏ v ∈ (p b).support, (p b v).factorial := by sorry
