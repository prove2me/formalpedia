-- Prove2me | Theorems.hex_c8.hex_8e.Thm_GlobalTheory_PtClosed_killIdeal_le_ker_app
-- name    : GlobalTheory.PtClosed.killIdeal_le_ker_app
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:31:09.262446+00:00
-- url     : https://prove2.me/theorems/c88e9aad-97fb-4d98-b785-43468277c7c9
-- title:
--   Pt Closed: kill Ideal le ker app
-- statement:
--   The Pt Closed construction uses the kill Ideal le ker app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealKilledByRingMapsWithPropertyLeKerApp.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealKilledByRingMapsWithPropertyLeKerApp.lean#L16-L37

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsKillIdeal
import Definitions.hex_b7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealKilledByRingMapsWithPropertyLeKerApp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PtClosed
open GlobalTheory GlobalTheory.PtClosed

theorem GlobalTheory.PtClosed.killIdeal_le_ker_app : ∀ (S : Scheme.{0}) (P : ∀ (R' : Type) [CommRing R'], (Sp R' ⟶ S) → Prop),
  (∀ (R' : Type) [CommRing R'] (R'' : Type) [CommRing R''] (g : R' →+* R'') (x : Sp R' ⟶ S),
    P R' x → P R'' (spMap g ≫ x)) →
  ∀ (R' : Type) [CommRing R'] (x : Sp R' ⟶ S), P R' x →
    ∀ (V : S.Opens) (hV : IsAffineOpen V), killIdeal (ptQ P V hV) ≤ RingHom.ker (x.app V).hom := by sorry
