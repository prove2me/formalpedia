-- Prove2me | Theorems.hex_b9.hex_79.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_kink
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.kink
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:45:50.677856+00:00
-- url     : https://prove2.me/theorems/b9793d72-c2f0-5197-b6bd-7a01922e542f
-- title:
--   St: kink
-- statement:
--   The St construction uses the kink property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L136-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L136-L196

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

theorem Formalism.MainNotions.AuxBlock8.Pf.St.kink {n' : ℕ} (hn : Even n') (TT : Finset (Fin n')) (q : ℝ) (hq : 2 ≤ q) (a W : Fin n' → ℝ)
    (ha : ∀ x ∈ TT, 0 ≤ a x) (hW : ∀ x, 0 ≤ W x) :
    ∑ y ∈ TT.filter (fun y => ¬ IsTypeV y),
      (if dMinus TT y = 0 then 0 else min (W y) (a (posAdd y (n' - dMinus TT y)) / q ^ dMinus TT y)) ≤
    ∑ x ∈ TT.filter (fun x => IsTypeV x),
      ∑' e : ℕ, (if Odd e then min (a x / q ^ e) (W (posAdd x e)) else 0) := by sorry
