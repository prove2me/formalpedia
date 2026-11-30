-- Prove2me | Theorems.hex_88.hex_2f.Thm_Formalism_L2_Th1_Top_GM_norm_27
-- name    : Formalism.L2.Th1.Top.GM.norm_27
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:20:00.894555+00:00
-- url     : https://prove2.me/theorems/882fe626-1ead-5d66-9bae-90da668387e4
-- title:
--   GM: norm 27
-- statement:
--   The GM construction uses the norm 27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/NormTwelveCubedEqOneOfFiveLePrime.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/NormTwelveCubedEqOneOfFiveLePrime.lean#L30-L32

import Definitions.hex_1f.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_GoodModelAll
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_fb.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_CmIntegralityOfTorsionPoints
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_59.hex_e4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJInt
import Definitions.hex_d9.hex_e2.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormTwelveCubedEqOneOfFiveLePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy jInv)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.Top.GM
variable (p : ℕ) [Fact p.Prime]

theorem Formalism.L2.Th1.Top.GM.norm_27 (h5 : 5 ≤ p) : ‖(27 : ℂ_[p])‖ = 1 := by sorry
