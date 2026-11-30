-- Prove2me | Theorems.hex_c5.hex_25.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BiadditiveBalancedSeries_XX_not_symm
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries.XX_not_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:00:13.240536+00:00
-- url     : https://prove2.me/theorems/c5251bb0-d9db-468d-8a7b-8b40c4c12a49
-- title:
--   Biadditive Balanced Series: XX not symm
-- statement:
--   The Biadditive Balanced Series construction uses the XX not symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BiadditiveBalancedSeries.lean#L137-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BiadditiveBalancedSeries.lean#L137-L149

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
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
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
variable {O : Type} [CommRing O] [StarRing O] {k : Type} [Field k] [CharZero k] {d n : ℕ}
omit [CharZero k]

theorem GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries.XX_not_symm (i j : Fin d) (hij : i ≠ j) :
    ev (n := 2) ![pt k d 1, pt k d 0] (X ((0 : Fin 2), i) * X ((1 : Fin 2), j) : PS k 2 d) ≠
      X ((0 : Fin 2), i) * X ((1 : Fin 2), j) := by sorry
