-- Prove2me | Theorems.hex_bb.hex_b5.Thm_GlobalTheory_HubLoc_ramIdx_eq_one
-- name    : GlobalTheory.HubLoc.ramIdx_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:45:27.394987+00:00
-- url     : https://prove2.me/theorems/bbb5fdf8-d8eb-5080-8df3-3332afe72d23
-- title:
--   Hub Loc: ram Idx eq one
-- statement:
--   The Hub Loc construction uses the ram Idx eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L94-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L94-L111

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HubLoc
open Formalism Formalism.BasicNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits
open scoped Pointwise

theorem GlobalTheory.HubLoc.ramIdx_eq_one {R : Ranks} (H : Host R) {l : ℕ} (hl : l.Prime) (hlN : ¬ l ∣ H.condN)
    (v : HeightOneSpectrum (𝓞 H.E)) (hv : v ∈ placesOver H.E l) :
    v.asIdeal.ramificationIdx ℤ = 1 := by sorry
