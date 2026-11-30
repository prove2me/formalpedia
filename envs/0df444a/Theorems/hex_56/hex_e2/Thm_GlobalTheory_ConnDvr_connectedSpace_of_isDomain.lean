-- Prove2me | Theorems.hex_56.hex_e2.Thm_GlobalTheory_ConnDvr_connectedSpace_of_isDomain
-- name    : GlobalTheory.ConnDvr.connectedSpace_of_isDomain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:26:02.607276+00:00
-- url     : https://prove2.me/theorems/56e2e769-ab0d-444e-86b1-7a575e22ac1b
-- title:
--   Conn Dvr: connected Space of is Domain
-- statement:
--   The Conn Dvr construction uses the connected Space of is Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ConnectedSpaceOfIsDomain.lean#L15-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ConnectedSpaceOfIsDomain.lean#L15-L39

import Mathlib
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_22.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfIsDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ConnDvr

theorem GlobalTheory.ConnDvr.connectedSpace_of_isDomain (X : Scheme.{0}) [IsDomain Γ(X, ⊤)] : ConnectedSpace X := by sorry
