-- Prove2me | Theorems.hex_a8.hex_c4.Thm_GlobalTheory_KeySpec_valueAt_of_point
-- name    : GlobalTheory.KeySpec.valueAt_of_point
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:19:45.973538+00:00
-- url     : https://prove2.me/theorems/a8c49cdb-18a6-5bfa-857c-2a6108784b32
-- title:
--   Key Spec: value At of point
-- statement:
--   The Key Spec construction uses the value At of point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/IsValueOfGeneric.lean#L16-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/IsValueOfGeneric.lean#L16-L43

import Mathlib
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsUnitThetaKeyRuleSmoothBase
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_26.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsValueOfGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyCl GlobalTheory.KeyPow GlobalTheory.KeySmoothBase
noncomputable section
open GlobalTheory GlobalTheory.KeySpec

theorem GlobalTheory.KeySpec.valueAt_of_point {κ : Rule} (hF : Funct κ) {S k : Type} [CommRing S] [Field k] [CharZero k] {y : KeyIn S} {u : S}
    (r : S →+* k) {xk : KeyIn k} (hk : KeyPB xk y r) (h : (κ k xk : k) = r u) : ValueAt κ y u (RingHom.ker r) := by sorry
