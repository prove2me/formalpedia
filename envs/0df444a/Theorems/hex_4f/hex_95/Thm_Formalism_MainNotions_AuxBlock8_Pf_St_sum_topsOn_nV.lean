-- Prove2me | Theorems.hex_4f.hex_95.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_sum_topsOn_nV
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.sum_topsOn_nV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:56:34.04013+00:00
-- url     : https://prove2.me/theorems/4f956102-a156-55f6-95b6-ee35b7b5d7b7
-- title:
--   St: sum tops On n V
-- statement:
--   The St construction uses the sum tops On n V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L359-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L359-L365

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
open Classical

theorem Formalism.MainNotions.AuxBlock8.Pf.St.sum_topsOn_nV (X : Inst D L) {p : ℕ} (hc : IsResidueClassZero D p) {t0 : HH D} (h0 : X.bs (stepP D p) t0 = t0)
    (F : HH D → ℝ) : ∑ s ∈ (topsOn X p t0).filter (fun s => ¬ IsV X p s), F s =
      ∑ i ∈ (topsPos D p t0).filter (fun i => ¬ IsTypeV i), F (phi D p t0 i) := by sorry
