-- Prove2me | Theorems.hex_b5.hex_9b.Thm_GlobalTheory_ConvSer_HeightOne_norm_le_pow_of_primitive
-- name    : GlobalTheory.ConvSer.HeightOne.norm_le_pow_of_primitive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:33:30.221353+00:00
-- url     : https://prove2.me/theorems/b59bf53e-7796-4945-b7d9-69b0b9e9646b
-- title:
--   Height One: norm le pow of primitive
-- statement:
--   The Height One construction uses the norm le pow of primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIsoMultiplicative.lean#L40-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIsoMultiplicative.lean#L40-L63

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
import Definitions.hex_b0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesEvalTsumOpenPolydiscPropertiesStatement
import Definitions.hex_6f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesEvalTsumUnitDiscPropertiesStatement
import Definitions.hex_ba.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesEvalOpenDiscPropertiesStatement
import Definitions.hex_b0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupHeightOneTorsionTowerStatement
import Definitions.hex_7e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupTorsionTowerExactOrderStatement
import Definitions.hex_5e.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormFormalGroupHeightOneTorsionTowerStatement
import Definitions.hex_13.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralPolynomialTorsionCharacterLevelStatement
import Definitions.hex_c8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLimitPowerSeriesAgreeOnAnnulusPointsStatement
import Definitions.hex_9e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralMvPowerSeriesTwoEqZeroOfVanishOnSquaresStatement
import Definitions.hex_44.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsoMultiplicative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.HeightOne

theorem GlobalTheory.ConvSer.HeightOne.norm_le_pow_of_primitive {K : Type} [NormedField K] [IsUltrametricDist K] {p : ℕ}
    (hp : p.Prime) {z : K} (hz : IsPrimitiveRoot z p) :
    ‖(p : K)‖ ≤ ‖z - 1‖ ^ (p - 1) := by sorry
