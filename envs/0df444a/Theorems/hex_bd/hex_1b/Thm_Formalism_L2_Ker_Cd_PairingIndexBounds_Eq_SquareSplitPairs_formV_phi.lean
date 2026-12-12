-- Prove2me | Theorems.hex_bd.hex_1b.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_SquareSplitPairs_formV_phi
-- name    : Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs.formV_phi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:47:34.580267+00:00
-- url     : https://prove2.me/theorems/bd1bf195-1655-5dc4-95c9-fa120edd45ca
-- title:
--   Square Split Pairs: form V phi
-- statement:
--   The Square Split Pairs construction uses the form V phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/SqLLaw.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/SqLLaw.lean#L24-L34

import Definitions.hex_e2.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLMat
import Definitions.hex_e2.hex_a0.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLLaw
import Theorems.hex_99.hex_cf.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_phi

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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq Formalism.L2.Th1.H
variable {D : Car}

theorem Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs.formV_phi {N N' : ℕ} (A : ℝ) (M : Matrix (Fin N') (Fin N') D.host.E) (x y : TaylorLogMetric.VC D N N') :
    Ker.formV A D.what₂.Tau N N' (phi M x) y =
      Ker.formV A D.what₂.Tau N N' x (phi (letI := D.host.cmStar; Mᴴ) y) := by sorry
