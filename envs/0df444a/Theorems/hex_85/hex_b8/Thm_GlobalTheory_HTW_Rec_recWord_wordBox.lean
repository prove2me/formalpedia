-- Prove2me | Theorems.hex_85.hex_b8.Thm_GlobalTheory_HTW_Rec_recWord_wordBox
-- name    : GlobalTheory.HTW.Rec.recWord_wordBox
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:56:00.60453+00:00
-- url     : https://prove2.me/theorems/85b8add7-ca07-5748-863e-5e3185892752
-- title:
--   Rec: rec Word word Box
-- statement:
--   The Rec construction uses the rec Word word Box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualSizeWordBoxesAndSizes.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualSizeWordBoxesAndSizes.lean#L15-L34

import Mathlib
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_69.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RoundedSizeBoundWindow
import Definitions.hex_3a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordMiAddHiLeTwoHeightStatement
import Definitions.hex_3a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordNonThickSizeBoundsStatement
import Definitions.hex_1c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordLetterEqPageWordStatement
import Definitions.hex_69.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MaxSizeAtNonThickPlaceLeParametersWindowEndsStatement
import Definitions.hex_08.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordBoxesAndSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec

theorem GlobalTheory.HTW.Rec.recWord_wordBox : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) {n : ℕ}
    (g : ZMod n → D.R.GG) (ψ : D.R.GG), Roomy L C → IsOrbit g ψ → WordBox L (recWord L j ε g) := by sorry
