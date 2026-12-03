-- Prove2me | Theorems.hex_53.hex_76.Thm_GlobalTheory_units_map_toZModPow_eq_one_iff
-- name    : GlobalTheory.units_map_toZModPow_eq_one_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:32:03.597886+00:00
-- url     : https://prove2.me/theorems/537601d3-a791-5cf5-83f8-c367782ff167
-- title:
--   Global Theory: units map to ZMod Pow eq one iff
-- statement:
--   The Global Theory construction uses the units map to ZMod Pow eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicAlgHomSubDvdOfXDvd.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicAlgHomSubDvdOfXDvd.lean#L10-L16

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_24.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntExistsPowSubNormLeOfExactLevelStatement
import Definitions.hex_46.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowPrimePowSubOneStatement
import Definitions.hex_95.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAlgHomSubDvdOfXDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory

theorem GlobalTheory.units_map_toZModPow_eq_one_iff (l : ℕ) [Fact l.Prime] (m : ℕ) (u : ℤ_[l]ˣ) :
    Units.map (PadicInt.toZModPow (p := l) m).toMonoidHom u = 1 ↔
      ‖(u : ℤ_[l]) - 1‖ ≤ ‖((l : ℕ) : ℤ_[l])‖ ^ m := by sorry
