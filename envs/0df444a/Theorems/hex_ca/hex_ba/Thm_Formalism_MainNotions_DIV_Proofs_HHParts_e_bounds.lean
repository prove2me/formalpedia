-- Prove2me | Theorems.hex_ca.hex_ba.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_e_bounds
-- name    : Formalism.MainNotions.DIV.Proofs.HHParts.e_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:33:34.711199+00:00
-- url     : https://prove2.me/theorems/caba1fd9-9e41-4f3e-90ed-e0350f14f550
-- title:
--   HHParts: e bounds
-- statement:
--   The HHParts construction uses the e bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L342-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L342-L366

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}

theorem Formalism.MainNotions.DIV.Proofs.HHParts.e_bounds (hN : SizeN L) (hK : SizeK L) (hLa : SizeLa L) (hBot : SizeBot L) (hEta : SizeEta L)
    (τ : D.what₂.Tau) (q : Fin D.R.m) :
    0 ≤ (((D.hc τ).e q : ℚ) : ℝ) ∧ (((D.hc τ).e q : ℚ) : ℝ) ≤ 4 * szPol L ^ 5 * L.sc.b := by sorry
