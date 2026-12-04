-- Prove2me | Theorems.hex_65.hex_be.Thm_GlobalTheory_Pst_NoLog_exists_full_frac
-- name    : GlobalTheory.Pst.NoLog.exists_full_frac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:33:11.570313+00:00
-- url     : https://prove2.me/theorems/65bea164-6097-5d02-b0fb-dd722c66f0f2
-- title:
--   No Log: exists full frac
-- statement:
--   The No Log construction uses the exists full frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsKummerFracCoboundaryFullGalois.lean#L8-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsKummerFracCoboundaryFullGalois.lean#L8-L90

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_1e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsKummerFracCoboundaryFullGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.NoLog

theorem GlobalTheory.Pst.NoLog.exists_full_frac : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) [IsDomain P.R.B] (K : FinExt l) (b b' : P.R.B), b ≠ 0 →
    (∀ g ∈ GK K, b * P.actQ g b' - P.actQ g b * b' = b * P.actQ g b * ((kummer P g : ℚ_[l]) • P.tB)) →
    ∃ x y : P.R.B, x ≠ 0 ∧ ∀ g : GQ l, x * P.actQ g y - P.actQ g x * y = x * P.actQ g x * ((kummer P g : ℚ_[l]) • P.tB) := by sorry
