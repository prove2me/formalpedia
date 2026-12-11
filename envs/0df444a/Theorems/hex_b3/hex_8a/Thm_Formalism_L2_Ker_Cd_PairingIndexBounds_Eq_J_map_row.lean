-- Prove2me | Theorems.hex_b3.hex_8a.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_map_row
-- name    : Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.map_row
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T16:00:25.261358+00:00
-- url     : https://prove2.me/theorems/b38adf9b-29b6-50d2-b87c-051f10faecba
-- title:
--   J: map row
-- statement:
--   The J construction uses the map row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/FinrankRow.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/FinrankRow.lean#L42-L46

import Definitions.hex_7a.hex_11.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemStandardThetaLatticeIffAdelicIdeal
import Definitions.hex_c1.hex_db.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_PullMulRight
import Definitions.hex_84.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_FinrankRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Car}

theorem Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.map_row {N N' : ℕ} (γ : Matrix.unitaryGroup (Fin N) D.host.E) (x : TaylorLogMetric.VC D N N') (i : Fin N') :
    rowE D N N' (phiU γ 1 x) i = phiU γ 1 (rowE D N N' x i) := by sorry
