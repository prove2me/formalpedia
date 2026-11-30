-- Prove2me | Theorems.hex_7b.hex_34.Thm_P2M_FubiniStudyChowHeightFormula__Adr_uniformBell_comp_coeff_29b21b655838
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_uniformBell_comp_coeff_29b21b655838
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:08:15.910268+00:00
-- url     : https://prove2.me/theorems/7b3400c2-bbb0-5efd-b6e5-a32837814874
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr uniform Bell comp coeff 29b21b655838: P2 M Fubini Study Chow Height Formula  Adr uniform Bell comp coeff 29b21b655838
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr uniform Bell comp coeff 29b21b655838 construction uses the P2 M Fubini Study Chow Height Formula  Adr uniform Bell comp coeff 29b21b655838 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsDividedPowersAug.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsDividedPowersAug.lean#L16-L32

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_04.hex_07.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_DpOfPre
import Definitions.hex_b5.hex_5a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ChooseFac
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
open PowerSeries

theorem P2M_FubiniStudyChowHeightFormula__Adr_uniformBell_comp_coeff_29b21b655838 (m : ℕ) {n N : ℕ} (hn : n ≠ 0) (hN : N ≠ 0) :
    n.uniformBell N ^ m * m.uniformBell (n * N) = m.uniformBell n * (m * n).uniformBell N := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«uniformBell_comp_coeff» := P2M_FubiniStudyChowHeightFormula__Adr_uniformBell_comp_coeff_29b21b655838
