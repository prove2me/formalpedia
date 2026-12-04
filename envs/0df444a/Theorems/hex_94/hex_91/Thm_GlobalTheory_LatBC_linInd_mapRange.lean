-- Prove2me | Theorems.hex_94.hex_91.Thm_GlobalTheory_LatBC_linInd_mapRange
-- name    : GlobalTheory.LatBC.linInd_mapRange
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:11:22.211233+00:00
-- url     : https://prove2.me/theorems/9491ec26-e0ef-56ac-86c8-137104fceff5
-- title:
--   Lat BC: lin Ind map Range
-- statement:
--   The Lat BC construction uses the lin Ind map Range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinIndMapRangeField.lean#L90-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinIndMapRangeField.lean#L90-L104

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinIndMapRangeField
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
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory GlobalTheory.LatBC

theorem GlobalTheory.LatBC.linInd_mapRange {O K P : Type} [CommRing O] [IsDomain O] [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {n : ℕ} {y : Fin n → P →₀ O} (hy : LinearIndependent O y) :
    LinearIndependent K (fun a => Finsupp.mapRange φ φ.map_zero (y a)) := by sorry
