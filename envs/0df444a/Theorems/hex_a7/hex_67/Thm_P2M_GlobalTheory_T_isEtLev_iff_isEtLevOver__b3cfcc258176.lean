-- Prove2me | Theorems.hex_a7.hex_67.Thm_P2M_GlobalTheory_T_isEtLev_iff_isEtLevOver__b3cfcc258176
-- name    : P2M_GlobalTheory_T_isEtLev_iff_isEtLevOver__b3cfcc258176
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:28:23.924243+00:00
-- url     : https://prove2.me/theorems/a767007a-743c-4c5b-9bf3-3bd1d2006d8f
-- title:
--   P2 M Global Theory T is Et Lev iff is Et Lev Over  b3cfcc258176: P2 M Global Theory T is Et Lev iff is Et Lev Over  b3cfcc258176
-- statement:
--   The P2 M Global Theory T is Et Lev iff is Et Lev Over  b3cfcc258176 construction uses the P2 M Global Theory T is Et Lev iff is Et Lev Over  b3cfcc258176 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsEtLevIffIsEtLevOverStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsEtLevIffIsEtLevOverStatement.lean#L7-L8

import Mathlib
import Definitions.hex_09.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevIffIsEtLevOver
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevIffIsEtLevOverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isEtLev_iff_isEtLevOver__b3cfcc258176 : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (S T : Scheme.{0}) (s : S ⟶ Sp R) (t : T ⟶ S) (s₁ : T ⟶ Sp R) (o : Obj b N s) (o₁ : Obj b N s₁) (m : ObjMap o₁ o t) (w0 : Ideal (𝓞 D.F)) (r : ℕ) (l : D.La → (𝟙_ (Over T) ⟶ o₁.A)), IsEtLev o₁ w0 r l ↔ IsEtLevOver o w0 r (T := Over.mk t) (fun y => ptOf m (l y)) := by sorry

alias «GlobalTheory».«T».«isEtLev_iff_isEtLevOver'» := P2M_GlobalTheory_T_isEtLev_iff_isEtLevOver__b3cfcc258176
