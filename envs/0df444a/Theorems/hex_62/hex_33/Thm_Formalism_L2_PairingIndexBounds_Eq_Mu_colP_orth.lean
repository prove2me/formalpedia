-- Prove2me | Theorems.hex_62.hex_33.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_colP_orth
-- name    : Formalism.L2.PairingIndexBounds.Eq.Mu.colP_orth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:27:36.66985+00:00
-- url     : https://prove2.me/theorems/6233f499-a52c-5259-9aab-1858bf29628b
-- title:
--   Mu: col P orth
-- statement:
--   The Mu construction uses the col P orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/RowSwApply.lean#L134-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/RowSwApply.lean#L134-L138

import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Definitions.hex_1c.hex_bf.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_RightMoveTrianglesOfUnit
import Definitions.hex_27.hex_aa.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MulIntegerMemBaseLattice
import Definitions.hex_29.hex_19.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_SecondConstantHolds
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_48.hex_4a.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_RowSwApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {N N' : ℕ}

theorem Formalism.L2.PairingIndexBounds.Eq.Mu.colP_orth (A : ℝ) (x y : TaylorLogMetric.VC D N N') :
    Ker.formV A D.what₂.Tau N N' (colP N N' x) (y - colP N N' y) = 0 := by sorry
