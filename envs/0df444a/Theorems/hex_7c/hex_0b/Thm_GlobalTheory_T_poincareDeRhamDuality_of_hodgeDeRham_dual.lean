-- Prove2me | Theorems.hex_7c.hex_0b.Thm_GlobalTheory_T_poincareDeRhamDuality_of_hodgeDeRham_dual
-- name    : GlobalTheory.T.poincareDeRhamDuality_of_hodgeDeRham_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:29:10.81397+00:00
-- url     : https://prove2.me/theorems/7c0be8d3-0889-57ca-9443-344904d71a8f
-- title:
--   T: poincare De Rham Duality of hodge De Rham dual
-- statement:
--   The T construction uses the poincare De Rham Duality of hodge De Rham dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareDeRhamDualityOfHodgeDeRhamDualStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareDeRhamDualityOfHodgeDeRhamDualStatement.lean#L14-L15

import Mathlib
import Definitions.hex_9c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareDeRhamDualityOfHodgeDeRhamDual
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_de.hex_c0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsPerfectOfIsDual_fc0ccd82ca571645
import Definitions.hex_8b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareDeRhamDualityOfHodgeDeRhamDualStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.poincareDeRhamDuality_of_hodgeDeRham_dual : GlobalTheory.Published.AbelianHodgeDeRham → GlobalTheory.Published.DualAbelianScheme → GlobalTheory.Published.PoincareDeRhamDuality := by sorry
