-- Prove2me | Theorems.hex_ca.hex_bf.Thm_GlobalTheory_ConnDvr_injective_or_le_ker
-- name    : GlobalTheory.ConnDvr.injective_or_le_ker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:26:17.27674+00:00
-- url     : https://prove2.me/theorems/cabfdbbf-642f-4ccb-9833-91463788141d
-- title:
--   Conn Dvr: injective or le ker
-- statement:
--   The Conn Dvr construction uses the injective or le ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ConnectedSpaceOfIsDomain.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ConnectedSpaceOfIsDomain.lean#L41-L48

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

theorem GlobalTheory.ConnDvr.injective_or_le_ker {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] (φ : V →+* K) :
    Function.Injective φ ∨ IsLocalRing.maximalIdeal V ≤ RingHom.ker φ := by sorry
