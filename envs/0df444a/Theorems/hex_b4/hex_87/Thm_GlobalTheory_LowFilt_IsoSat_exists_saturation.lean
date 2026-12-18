-- Prove2me | Theorems.hex_b4.hex_87.Thm_GlobalTheory_LowFilt_IsoSat_exists_saturation
-- name    : GlobalTheory.LowFilt.IsoSat.exists_saturation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:15:15.578335+00:00
-- url     : https://prove2.me/theorems/b487a5a5-74f4-5d0d-92f3-9e237de92065
-- title:
--   Iso Sat: exists saturation
-- statement:
--   The Iso Sat construction uses the exists saturation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicSaturatedSubmoduleOfFinrankLe.lean#L57-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicSaturatedSubmoduleOfFinrankLe.lean#L57-L88

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_ed.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerDatumOfIsotropicSaturated
import Definitions.hex_ba.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignature
import Definitions.hex_ce.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfIndefinite
import Definitions.hex_fe.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicSaturatedSubmoduleOfFinrankLe
import Theorems.hex_10.hex_ad.Thm_GlobalTheory_RegBound_exists_saturation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.LowFilt GlobalTheory.LowFilt.IsoSat
open ReciprocityTheory.ChartRestriction.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LowFilt.IsoSat.exists_saturation (D : Datum H) (W : Submodule (𝓞 E) D.La) (hW : W ≤ perp D W) :
    ∃ Z : Submodule (𝓞 E) D.La, IsIsoSat D Z ∧ Module.finrank (𝓞 E) Z = Module.finrank (𝓞 E) W := by sorry
