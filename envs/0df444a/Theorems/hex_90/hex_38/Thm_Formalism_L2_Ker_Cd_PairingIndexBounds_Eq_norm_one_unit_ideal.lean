-- Prove2me | Theorems.hex_90.hex_38.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_norm_one_unit_ideal
-- name    : Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.norm_one_unit_ideal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:41:27.153128+00:00
-- url     : https://prove2.me/theorems/90386af9-d7ee-59d6-9088-69e7061bccbf
-- title:
--   Eq: norm one unit ideal
-- statement:
--   The Eq construction uses the norm one unit ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/NormOneUnitIdeal.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/NormOneUnitIdeal.lean#L41-L47

import Definitions.hex_85.hex_52.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_ReductionOf
import Definitions.hex_84.hex_64.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Matrix
open Formalism.L2.Ker.Cd.IntegralLatticeDensity
variable (D : Car)

theorem Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.norm_one_unit_ideal : NormOneUnitIdeal D := by sorry
