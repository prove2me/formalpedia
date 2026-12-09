-- Prove2me | Theorems.hex_53.hex_c0.Thm_Formalism_L2_Col_coordLattice_selfDual_zero
-- name    : Formalism.L2.Col.coordLattice_selfDual_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T17:57:42.865487+00:00
-- url     : https://prove2.me/theorems/53c0d5a6-b046-5c83-9c09-7038cee6944b
-- title:
--   Col: coord Lattice self Dual zero
-- statement:
--   The Col construction uses the coord Lattice self Dual zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualEqStd.lean#L84-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualEqStd.lean#L84-L92

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_96.hex_c7.Def_Formalism_LocalToGlobal_Columns_TiedHK
import Definitions.hex_17.hex_e1.Def_Formalism_LocalToGlobal_Columns_ThBaseCompanion
import Definitions.hex_65.hex_7c.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualEqStd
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

theorem Formalism.L2.Col.coordLattice_selfDual_zero (hS : SpStd d.toColBase) : d.sp.crdLat0 (d.sp.X 0).L0 = stdLat d.X.E d.R.k := by sorry
