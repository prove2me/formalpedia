-- Prove2me | Theorems.hex_b3.hex_21.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_real_le
-- name    : Formalism.MainNotions.Proposition5Numerics.DdG.real_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:06:11.409282+00:00
-- url     : https://prove2.me/theorems/b3219aac-b7d8-5d81-8ecf-680e1f4c6794
-- title:
--   Dd G: real le
-- statement:
--   The Dd G construction uses the real le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L71-L78

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG

theorem Formalism.MainNotions.Proposition5Numerics.DdG.real_le {p : ℕ} (hp : 0 < p) (D a b : ℕ) (h : p ^ D * a ≤ b) :
    (a : ℝ) ≤ (b : ℝ) / (p : ℝ) ^ D + (b : ℝ) / (p : ℝ) ^ D / 100 := by sorry
