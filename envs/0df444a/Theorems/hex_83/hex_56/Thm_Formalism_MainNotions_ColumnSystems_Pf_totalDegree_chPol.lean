-- Prove2me | Theorems.hex_83.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_totalDegree_chPol
-- name    : Formalism.MainNotions.ColumnSystems.Pf.totalDegree_chPol
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:17:15.07293+00:00
-- url     : https://prove2.me/theorems/83566bb4-ec82-5415-8ae6-dd7a4ba17b52
-- title:
--   Pf: total Degree ch Pol
-- statement:
--   The Pf construction uses the total Degree ch Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L159-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L159-L168

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] {N r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.totalDegree_chPol {K : Type*} [CommSemiring K] (LL : ChainLetters N) (y : MvPolynomial (Fin N × Fin r) K)
    (hy : y ∈ chPol K r LL) : y.totalDegree ≤ ∑ a, LL.deg a := by sorry
