-- Prove2me | Theorems.hex_7c.hex_9a.Thm_Formalism_L2_SG_Pf_cell_move
-- name    : Formalism.L2.SG.Pf.cell_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:55:41.187126+00:00
-- url     : https://prove2.me/theorems/7c9a4f62-0ba3-5db1-a04b-892eb5241120
-- title:
--   Pf: cell move
-- statement:
--   The Pf construction uses the cell move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L242-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L242-L256

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] {N : ℕ}

theorem Formalism.L2.SG.Pf.cell_move {L U L' U' P P' : Matrix (Fin N) (Fin N) K} (hL : IsLoUni L) (hU : IsUpUni U)
    (hL' : IsLoUni L') (hU' : IsUpUni U') (e : L * P * U = L' * P' * U') :
    IsLoUni (L'⁻¹ * L) ∧ IsUpUni (U' * U⁻¹) ∧ (L'⁻¹ * L) * P = P' * (U' * U⁻¹) ∧
      L' * (L'⁻¹ * L) = L ∧ (U' * U⁻¹) * U = U' := by sorry
