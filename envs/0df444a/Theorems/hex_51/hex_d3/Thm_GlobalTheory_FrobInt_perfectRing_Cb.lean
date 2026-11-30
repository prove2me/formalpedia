-- Prove2me | Theorems.hex_51.hex_d3.Thm_GlobalTheory_FrobInt_perfectRing_Cb
-- name    : GlobalTheory.FrobInt.perfectRing_Cb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:41:33.282724+00:00
-- url     : https://prove2.me/theorems/51d3cacf-91d1-5fbf-9523-3d4d829080c2
-- title:
--   Frob Int: perfect Ring Cb
-- statement:
--   The Frob Int construction uses the perfect Ring Cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusIntegralityWittTiltAinf.lean#L264-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusIntegralityWittTiltAinf.lean#L264-L271

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.FrobInt

theorem GlobalTheory.FrobInt.perfectRing_Cb (l : ℕ) [Fact l.Prime] : PerfectRing (Cb l) l := by sorry
