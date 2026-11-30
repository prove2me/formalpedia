-- Prove2me | Theorems.hex_66.hex_ee.Thm_GlobalTheory_HTW_Rec_sum_count_Icc
-- name    : GlobalTheory.HTW.Rec.sum_count_Icc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:20:27.215114+00:00
-- url     : https://prove2.me/theorems/66ee8566-9f47-552f-b2b8-f6fe779bc0e3
-- title:
--   Rec: sum count Icc
-- statement:
--   The Rec construction uses the sum count Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualJumpsMemWindowBox.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualJumpsMemWindowBox.lean#L14-L35

import Mathlib
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_91.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordJumpsInWindowsStatement
import Definitions.hex_cd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordSmallJumpsCardStatement
import Definitions.hex_1c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordLetterEqPageWordStatement
import Definitions.hex_fd.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualJumpsMemWindowBox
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

theorem GlobalTheory.HTW.Rec.sum_count_Icc (s : Multiset ℤ) (η : ℕ) :
    ∑ u ∈ Finset.Icc (-(η : ℤ)) η, ((s.count u : ℕ) : ℤ) =
      ((s.filter fun u : ℤ => |u| ≤ (η : ℤ)).card : ℤ) := by sorry
