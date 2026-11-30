-- Prove2me | Theorems.hex_c7.hex_b5.Thm_GlobalTheory_HondaCM3_ltLog_map
-- name    : GlobalTheory.HondaCM3.ltLog_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:03:47.280446+00:00
-- url     : https://prove2.me/theorems/c7b56240-5feb-561c-a19c-aad0fdd58220
-- title:
--   Honda CM3: lt Log map
-- statement:
--   The Honda CM3 construction uses the lt Log map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OneSubTwoOmegaSq.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OneSubTwoOmegaSq.lean#L25-L29

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_e5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmMultiplierIntegralSeriesAtInertPrimeProofStatement
import Definitions.hex_61.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightTwoFormalGroupUnramifiedMultiplierStatement
import Definitions.hex_54.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FormalGroupHeightLeTwoGoodReductionStatement
import Definitions.hex_f6.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsIntegralHondaLogarithmPairShortWeierstrassStatement
import Definitions.hex_f0.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MaxUnramifiedResidueAlgClosedAndFrobeniusLiftStatement
import Definitions.hex_93.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHomotheticPeriodPairLatticeStatement
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_35.hex_e6.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_FinalOfNRDense
import Definitions.hex_51.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubTwoOmegaSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.HondaCM3

theorem GlobalTheory.HondaCM3.ltLog_map {K L : Type} [Field K] [Field L] (φ : K →+* L) (l : ℕ) :
    PowerSeries.map φ (ltLog K l) = ltLog L l := by sorry
