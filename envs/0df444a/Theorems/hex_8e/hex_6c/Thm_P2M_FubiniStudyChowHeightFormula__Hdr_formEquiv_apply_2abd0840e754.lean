-- Prove2me | Theorems.hex_8e.hex_6c.Thm_P2M_FubiniStudyChowHeightFormula__Hdr_formEquiv_apply_2abd0840e754
-- name    : P2M_FubiniStudyChowHeightFormula__Hdr_formEquiv_apply_2abd0840e754
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:38:30.230226+00:00
-- url     : https://prove2.me/theorems/8e6cc432-177b-5e6d-97d7-ba9b1a3af38d
-- title:
--   P2 M Fubini Study Chow Height Formula  Hdr form Equiv apply 2abd0840e754: P2 M Fubini Study Chow Height Formula  Hdr form Equiv apply 2abd0840e754
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Hdr form Equiv apply 2abd0840e754 construction uses the P2 M Fubini Study Chow Height Formula  Hdr form Equiv apply 2abd0840e754 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/AbelianHodgeDeRham/Bridge.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/AbelianHodgeDeRham/Bridge.lean#L61-L62

import Mathlib
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_7e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairRestrictionInjectiveFirstCohomology
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_19.hex_ec.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_AbelianDeRhamPage
import Definitions.hex_3e.hex_19.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Hdr
variable {R R' : Type} [CommRing R] [CommRing R'] {X X' : Scheme.{0}}

theorem P2M_FubiniStudyChowHeightFormula__Hdr_formEquiv_apply_2abd0840e754 (s : X ⟶ Sp R) (hcl : ClosedForm s = ⊤) (hinj : Function.Injective (clForm s))
    (ω : GlobForm s) : (formEquiv s hcl hinj ω).1 = clForm s ⟨ω, hcl ▸ trivial⟩ := by sorry

alias «FubiniStudyChowHeightFormula₂».«Hdr».«formEquiv_apply» := P2M_FubiniStudyChowHeightFormula__Hdr_formEquiv_apply_2abd0840e754
