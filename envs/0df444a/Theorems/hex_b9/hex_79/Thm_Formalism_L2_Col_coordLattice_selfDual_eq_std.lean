-- Prove2me | Theorems.hex_b9.hex_79.Thm_Formalism_L2_Col_coordLattice_selfDual_eq_std
-- name    : Formalism.L2.Col.coordLattice_selfDual_eq_std
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T17:57:43.127792+00:00
-- url     : https://prove2.me/theorems/b979aeda-4bfa-5005-ad8f-70a2c462d4d7
-- title:
--   Col: coord Lattice self Dual eq std
-- statement:
--   The Col construction uses the coord Lattice self Dual eq std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualEqStd.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualEqStd.lean#L73-L82

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_96.hex_c7.Def_Formalism_LocalToGlobal_Columns_TiedHK
import Definitions.hex_17.hex_e1.Def_Formalism_LocalToGlobal_Columns_ThBaseCompanion
import Definitions.hex_65.hex_7c.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualEqStd
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat}

theorem Formalism.L2.Col.coordLattice_selfDual_eq_std (hS : SpStd d.toColBase) (i : ℕ) (hi : i ≤ d.R.m) :
    Formalism.L2.Herm.crdLat (d.sp.X i) (d.sp.X i).L0 = stdLat d.X.E (d.sp.X i).rank := by sorry
