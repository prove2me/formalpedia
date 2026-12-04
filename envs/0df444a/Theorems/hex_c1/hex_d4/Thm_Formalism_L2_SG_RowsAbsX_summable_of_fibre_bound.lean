-- Prove2me | Theorems.hex_c1.hex_d4.Thm_Formalism_L2_SG_RowsAbsX_summable_of_fibre_bound
-- name    : Formalism.L2.SG.RowsAbsX.summable_of_fibre_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:09:55.045383+00:00
-- url     : https://prove2.me/theorems/c1d47ca9-b4c6-5a81-bac7-e30d3c9e2190
-- title:
--   Rows Abs X: summable of fibre bound
-- statement:
--   The Rows Abs X construction uses the summable of fibre bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RowsAbsX.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RowsAbsX.lean#L17-L39

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_0b.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RowsAbsX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsAbsX
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.RowsAbsX.summable_of_fibre_bound {P T : Type*} (A : P → T → Prop)
    (hA : ∀ p p' t, A p t → A p' t → p = p') (g : T → ℝ) (hg0 : ∀ t, 0 ≤ g t) (hg : Summable g)
    (F : P → ℝ) (hF0 : ∀ p, 0 ≤ F p) (hF : ∀ p, F p ≤ ∑' t : {t // A p t}, g t) : Summable F := by sorry
