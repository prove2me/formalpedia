-- Prove2me | Theorems.hex_93.hex_24.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_star_sqrt_neg
-- name    : Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.star_sqrt_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:06:11.31131+00:00
-- url     : https://prove2.me/theorems/9324848a-12bf-5065-af59-d6b10a59013b
-- title:
--   J: star sqrt neg
-- statement:
--   The J construction uses the star sqrt neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/SecondConstantHolds.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/SecondConstantHolds.lean#L18-L19

import Definitions.hex_8c.hex_a4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_HenselQuad
import Definitions.hex_8e.hex_5e.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JFinal
import Definitions.hex_d9.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StarSqrtNeg
import Definitions.hex_ee.hex_dd.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SecondConstantHolds
import Theorems.hex_7c.hex_de.Thm_UpperTheory_Reformulated_B_StarSqrtNeg_star_sqrt_neg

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

theorem Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.star_sqrt_neg (x : D.host.E) (n : ℕ) (hn : 0 < n) (hx : x ^ 2 = -(n : D.host.E)) : star x = -x := by sorry
