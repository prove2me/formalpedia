-- Prove2me | Theorems.hex_cd.hex_52.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_dMinus_spec
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.dMinus_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:27:16.753124+00:00
-- url     : https://prove2.me/theorems/cd529cac-64fc-4730-b6a3-c2140f51f369
-- title:
--   St: d Minus spec
-- statement:
--   The St construction uses the d Minus spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L107-L114

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.St.dMinus_spec {n' : ℕ} (TT : Finset (Fin n')) (y : Fin n') (hd : dMinus TT y ≠ 0) :
    0 < dMinus TT y ∧ dMinus TT y ≤ n' ∧ posAdd y (n' - dMinus TT y) ∈ TT ∧
      IsTypeV (posAdd y (n' - dMinus TT y)) := by sorry
