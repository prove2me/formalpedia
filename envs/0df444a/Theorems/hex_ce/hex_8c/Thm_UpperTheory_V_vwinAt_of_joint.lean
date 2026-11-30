-- Prove2me | Theorems.hex_ce.hex_8c.Thm_UpperTheory_V_vwinAt_of_joint
-- name    : UpperTheory.V.vwinAt_of_joint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:19:31.375223+00:00
-- url     : https://prove2.me/theorems/ce8cd8c9-edc5-55d2-adc6-3f485e26af28
-- title:
--   V: vwin At of joint
-- statement:
--   The V construction uses the vwin At of joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/AdmissibleOfPageN.lean#L41-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/AdmissibleOfPageN.lean#L41-L129

import Definitions.hex_a9.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimeSetBoundDataOfPrimitiveChar
import Definitions.hex_7a.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_logpair
import Definitions.hex_16.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_bigpair
import Definitions.hex_8a.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_LogConductorMulHeightLeOfPageN
import Definitions.hex_e3.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_minusle
import Definitions.hex_fb.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_ErrorTermsLeSqrtExpRpow
import Definitions.hex_0e.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_ConductorBoundsOfIsChiField
import Definitions.hex_29.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_IsCMFieldOfIsChiField
import Definitions.hex_f4.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_AdmissibleOfPageN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open UpperTheory UpperTheory.V
open Formalism.HC UpperTheory.Top

theorem UpperTheory.V.vwinAt_of_joint {Ct : ℝ} (hC : 1 ≤ Ct) (hJ : JointWin Ct) (hc : ThmBc Ct) (ψ : PChar) : VWinAt ψ Ct := by sorry
