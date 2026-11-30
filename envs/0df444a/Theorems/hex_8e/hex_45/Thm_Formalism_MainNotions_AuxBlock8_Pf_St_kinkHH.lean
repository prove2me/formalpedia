-- Prove2me | Theorems.hex_8e.hex_45.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_kinkHH
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.kinkHH
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:45:50.684523+00:00
-- url     : https://prove2.me/theorems/8e4592b3-a50d-55fc-9b96-979ae9440150
-- title:
--   St: kink HH
-- statement:
--   The St construction uses the kink HH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L369-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L369-L438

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

theorem Formalism.MainNotions.AuxBlock8.Pf.St.kinkHH (X : Inst D L) (P : ParameterChoice' D L) {a b : HH D → ℤ} (hW : InWin L a b) {p : ℕ} (hp : p.Prime)
    (hc : IsResidueClassZero D p) (h1 : Even (addOrderOf (hP D p))) {t0 : HH D} (h0 : X.bs (stepP D p) t0 = t0) {j : ℕ}
    (hj : j ∈ SizeData₂.lifts D) :
    (∑ s ∈ (topsOn X p t0).filter (fun s => ¬ IsV X p s), (fillG X b j (false, s) - (b s : ℝ))) +
      (∑ y ∈ (topsPos D p t0).filter (fun y => ¬ IsTypeV y),
        (if dMinus (topsPos D p t0) y = 0 then 0 else
          min (wPos D p t0 b y : ℝ) ((wPos D p t0 a (posAdd y (addOrderOf (hP D p) - dMinus (topsPos D p t0) y)) : ℝ) /
            (p : ℝ) ^ dMinus (topsPos D p t0) y))) ≤
    (∑ s ∈ (topsOn X p t0).filter (fun s => IsV X p s), Mn X a b p j s) +
      (Nv X p t0 : ℝ) * (L.sc.b' / L.sc.x + L.etaSz) := by sorry
