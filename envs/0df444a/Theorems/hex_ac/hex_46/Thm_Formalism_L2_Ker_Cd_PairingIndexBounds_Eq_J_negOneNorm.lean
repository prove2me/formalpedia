-- Prove2me | Theorems.hex_ac.hex_46.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_negOneNorm
-- name    : Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.negOneNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:59:07.643931+00:00
-- url     : https://prove2.me/theorems/ac465c1a-8c3f-55ef-bfc8-9d8db01ea103
-- title:
--   J: neg One Norm
-- statement:
--   The J construction uses the neg One Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/SecondConstantHolds.lean#L29-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/SecondConstantHolds.lean#L29-L57

import Definitions.hex_8c.hex_a4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_HenselQuad
import Definitions.hex_8e.hex_5e.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JFinal
import Definitions.hex_d9.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StarSqrtNeg
import Definitions.hex_ee.hex_dd.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SecondConstantHolds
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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Car}

theorem Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.negOneNorm (D : Car) : NegOneNorm D := by sorry
