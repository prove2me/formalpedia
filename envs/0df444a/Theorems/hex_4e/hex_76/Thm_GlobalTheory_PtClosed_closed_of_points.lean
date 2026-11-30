-- Prove2me | Theorems.hex_4e.hex_76.Thm_GlobalTheory_PtClosed_closed_of_points
-- name    : GlobalTheory.PtClosed.closed_of_points
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:08:13.248361+00:00
-- url     : https://prove2.me/theorems/4e763d1e-c4c4-4155-9660-2554c9bf054d
-- title:
--   Pt Closed: closed of points
-- statement:
--   The Pt Closed construction uses the closed of points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedOfLocalIdealPointProperty.lean#L13-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedOfLocalIdealPointProperty.lean#L13-L62

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsKillIdeal
import Definitions.hex_1f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealRepresentsOfAwayCoverStatement
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenCoverIdealRepresentsStatement
import Definitions.hex_09.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealKilledByRingMapsWithPropertyLeKerAppStatement
import Definitions.hex_0f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePointPropertyOfLeKerAppStatement
import Definitions.hex_6a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfLocalIdealPointProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PtClosed

theorem GlobalTheory.PtClosed.closed_of_points : ∀ (S : Scheme.{0}) (P : ∀ (R' : Type) [CommRing R'], (Sp R' ⟶ S) → Prop),
  (∀ (R' : Type) [CommRing R'] (R'' : Type) [CommRing R''] (g : R' →+* R'') (x : Sp R' ⟶ S), P R' x → P R'' (spMap g ≫ x)) →
  (∀ (R' : Type) [CommRing R'] (x : Sp R' ⟶ S) (t : Finset R'), Ideal.span (t : Set R') = ⊤ →
     (∀ r ∈ t, P (Localization.Away r) (spMap (algebraMap R' (Localization.Away r)) ≫ x)) → P R' x) →
  (∀ z : S, ∃ (U : S.Opens) (hU : IsAffineOpen U), z ∈ U ∧ ∃ K : Ideal Γ(S, U),
     ∀ (R' : Type) [CommRing R'] (f : Γ(S, U) →+* R'), P R' (spMap f ≫ hU.fromSpec) ↔ K ≤ RingHom.ker f) →
  ∃ (Z : Scheme.{0}) (i : Z ⟶ S), IsClosedImmersion i ∧
    ∀ (R' : Type) [CommRing R'] (x : Sp R' ⟶ S), (∃ y : Sp R' ⟶ Z, y ≫ i = x) ↔ P R' x := by sorry
