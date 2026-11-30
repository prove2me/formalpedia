-- Prove2me | Theorems.hex_ae.hex_81.Thm_Formalism_MainNotions_BridgeLemma_separating_interval_real
-- name    : Formalism.MainNotions.BridgeLemma.separating_interval_real
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:24:04.925182+00:00
-- url     : https://prove2.me/theorems/ae8146fd-04db-5bfc-a1e2-73be3d4d1301
-- title:
--   Bridge Lemma: separating interval real
-- statement:
--   The Bridge Lemma construction uses the separating interval real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L238-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L238-L258

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped nonZeroDivisors
variable (D : D7) (large₂ : SizeData₂ D)

theorem Formalism.MainNotions.BridgeLemma.separating_interval_real (v Δ x y : ℝ) (hΔ : 5 ≤ Δ)
    (hxy : (x = v - 1 / 2 - Δ ∧ y = v - 1 / 2 - 0) ∨ (x = v - 1 / 2 - 0 ∧ y = v - 1 / 2 - Δ)) :
    x ≠ y ∧ 5 / 2 - v ≤ Δ / 2 - v ∧ min (-x) (-y) < 5 / 2 - v ∧ Δ / 2 - v < max (-x) (-y) ∧
      ∀ z ∈ Set.Icc (5 / 2 - v) (Δ / 2 - v), 2 ≤ |z + x| ∧ 2 ≤ |z + y| := by sorry
