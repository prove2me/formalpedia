-- Prove2me | Theorems.hex_95.hex_c6.Thm_PI_RWS_minor_hom
-- name    : PI.RWS.minor_hom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:19:08.691295+00:00
-- url     : https://prove2.me/theorems/95c6d150-0e81-43a6-a1b2-ee54ded29b63
-- title:
--   RWS: minor hom
-- statement:
--   The RWS construction uses the minor hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RowWeightSpan/RowWtSpanOfBideterminant.lean#L25-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RowWeightSpan/RowWtSpanOfBideterminant.lean#L25-L42

import Mathlib
import Definitions.hex_25.hex_f2.Def_Formalism_PeriodIntegrals_RowWtSpan
import Definitions.hex_07.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowWeightSpan_RowWtSpanOfBideterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open PI PI.RWS
open PI.RW

theorem PI.RWS.minor_hom {K : Type} [CommRing K] {k s : ℕ} (a : Fin k) (I : Fin s → Fin k) (hs : s ≤ k) :
    IsWeightedHomogeneous (rowW a) (initMinor K I hs)
      (Finset.univ.filter fun p => I p = a).card := by sorry
