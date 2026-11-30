-- Prove2me | Theorems.hex_b6.hex_6e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_aPlus_arg
-- name    : Formalism.MainNotions.DIV.Proofs.HHParts.aPlus_arg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:20:32.14728+00:00
-- url     : https://prove2.me/theorems/b66e52ad-c29b-579a-899b-1276c5fb3b12
-- title:
--   HHParts: a Plus arg
-- statement:
--   The HHParts construction uses the a Plus arg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L667-L679
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L667-L679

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

theorem Formalism.MainNotions.DIV.Proofs.HHParts.aPlus_arg (j : ℕ) (hj1 : 1 ≤ j) (ρ : D.what₂.Tau) (i : ℕ) :
    Formalism.BasicNotions.DV.aPlus D j ρ i + (((D.R.sigW j).1 : ℕ) : ℝ) - (i : ℝ) =
      ((Formalism.BasicNotions.DV.sigPar D ρ i : ℚ) : ℝ) + ((Formalism.BasicNotions.DV.eQ D j ρ : ℚ) : ℝ) - ((D.R.t : ℝ) - 1) / 2 := by sorry
