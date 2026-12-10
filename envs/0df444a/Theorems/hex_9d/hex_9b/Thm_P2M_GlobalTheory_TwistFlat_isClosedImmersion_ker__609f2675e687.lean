-- Prove2me | Theorems.hex_9d.hex_9b.Thm_P2M_GlobalTheory_TwistFlat_isClosedImmersion_ker__609f2675e687
-- name    : P2M_GlobalTheory_TwistFlat_isClosedImmersion_ker__609f2675e687
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:25:21.036372+00:00
-- url     : https://prove2.me/theorems/9d9bb290-5bbb-5717-b922-9a9c2265b4f5
-- title:
--   P2 M Global Theory Twist Flat is Closed Immersion ker  609f2675e687: P2 M Global Theory Twist Flat is Closed Immersion ker  609f2675e687
-- statement:
--   The P2 M Global Theory Twist Flat is Closed Immersion ker  609f2675e687 construction uses the P2 M Global Theory Twist Flat is Closed Immersion ker  609f2675e687 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedImmersionFibreOverPointToBaseChange.lean#L10-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedImmersionFibreOverPointToBaseChange.lean#L10-L38

import Mathlib
import Definitions.hex_26.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcR
import Definitions.hex_85.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionFibreOverPointToBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TwistFlat

theorem P2M_GlobalTheory_TwistFlat_isClosedImmersion_ker__609f2675e687 : ∀ {R : Type} [CommRing R] (A : Over (Sp R)) {T : Over (Sp R)} {V : Type} [CommRing V] (φ : Sp V ⟶ T.left) {H : Over (Sp R)} (h : H ⟶ A ⊗ T), IsClosedImmersion h.left → IsClosedImmersion (GlobalTheory.TwistFlat.kerι A φ h).left := by sorry

alias «GlobalTheory».«TwistFlat».«isClosedImmersion_kerι» := P2M_GlobalTheory_TwistFlat_isClosedImmersion_ker__609f2675e687
