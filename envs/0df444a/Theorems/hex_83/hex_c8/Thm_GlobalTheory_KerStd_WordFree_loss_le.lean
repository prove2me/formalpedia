-- Prove2me | Theorems.hex_83.hex_c8.Thm_GlobalTheory_KerStd_WordFree_loss_le
-- name    : GlobalTheory.KerStd.WordFree.loss_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:18:00.5272+00:00
-- url     : https://prove2.me/theorems/83c8e02f-3bc7-50c5-8215-c30a8e1b11b2
-- title:
--   Word Free: loss le
-- statement:
--   The Word Free construction uses the loss le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WordFreeNumberLeOrbitBound.lean#L111-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WordFreeNumberLeOrbitBound.lean#L111-L161

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordFreeNumberLeOrbitBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.InvariantFactorPaths.G7 (lgN)
open Formalism.MainNotions.OrbitPlaces (Pl orbMap orbLoc Ent Shape OrbOK)
open PI.OrbBoundFW
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.WordFree
variable {D : D7} {L : SizeData₂ D}

theorem GlobalTheory.KerStd.WordFree.loss_le (Lc : product_zeroth_first_parts.Loc) {a M c1 c2 : ℝ} (ha : 1 < a) (hla : (Lc.l : ℝ) ≤ a)
    (hM0 : (Lc.N0 : ℝ) ≤ M) (hM1 : (Lc.N1 : ℝ) ≤ M) (hM : 1 ≤ M) (h1 : 5 ≤ c1) (h2 : 4 ≤ c2)
    (hl : 1 < Lc.l)
    (hal : ∀ s, (alLoc Lc s : ℝ) ≤ 2 * a) (hsz : ∀ s, (Lc.size s : ℝ) ≤ a ^ 2) :
    ((∑ s : ZMod Lc.d, ((Lc.N1 : ℝ) * lgN Lc.l (alLoc Lc s) +
        (Lc.N0 : ℝ) * Lc.N1 * lgN Lc.l (Lc.size s - alLoc Lc s))) +
      ∑ s ∈ Lc.TT, ((lgN Lc.l (alLoc Lc s) : ℝ)) ^ 2) ≤
    c1 * (Lc.d : ℝ) * M ^ 2 * Real.logb Lc.l (2 * a) +
      c2 * (Lc.TT.card : ℝ) * Real.logb Lc.l (2 * a) ^ 2 := by sorry
