-- Prove2me | Theorems.hex_ba.hex_3e.Thm_UpperTheory_KN_crisComparison_ainf_eq_deRhamComparison
-- name    : UpperTheory.KN.crisComparison_ainf_eq_deRhamComparison
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:25.559487+00:00
-- url     : https://prove2.me/theorems/ba3e3f1f-9e96-52cd-ae41-5d36d5369f50
-- title:
--   KN: cris Comparison ainf eq de Rham Comparison
-- statement:
--   The KN construction uses the cris Comparison ainf eq de Rham Comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/CrisComparisonAinfEqDeRhamComparison.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/CrisComparisonAinfEqDeRhamComparison.lean#L9-L15

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_f9.hex_9a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_CrisComparisonAinfEqDeRhamComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

theorem UpperTheory.KN.crisComparison_ainf_eq_deRhamComparison :
    ∀ (l : ℕ) [Fact l.Prime] (Pl : LocPrime l) (AI : LocAinf l Pl) (Td : LocTied l Pl AI) (w : Ainf l), GlobalTheory.BKGal.JumpDR.cB Td (acrisToBcris l (ainfToAcris l w)) = GlobalTheory.BKGal.JumpDR.cD Td (ainfToBdRp l w) := by sorry
