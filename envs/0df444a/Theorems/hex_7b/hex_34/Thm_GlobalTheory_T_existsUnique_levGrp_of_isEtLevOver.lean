-- Prove2me | Theorems.hex_7b.hex_34.Thm_GlobalTheory_T_existsUnique_levGrp_of_isEtLevOver
-- name    : GlobalTheory.T.existsUnique_levGrp_of_isEtLevOver
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:28:23.924661+00:00
-- url     : https://prove2.me/theorems/7b34db2b-6d3c-4c7f-9a5d-ba12d3b63659
-- title:
--   T: exists Unique lev Grp of is Et Lev Over
-- statement:
--   The T construction uses the exists Unique lev Grp of is Et Lev Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtLevRelExistsUniqueStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtLevRelExistsUniqueStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtLevRelExistsUnique
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtLevRelExistsUniqueStatement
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

theorem GlobalTheory.T.existsUnique_levGrp_of_isEtLevOver : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (S : Scheme.{0}) (s : S ⟶ Sp R) (o : Obj b N s) (w0 : Ideal (𝓞 D.F)) (r : ℕ) (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ S) (l l' : D.La → (Over.mk x ⟶ o.A)), IsEtLevOver o w0 r l → IsEtLevOver o w0 r l' → ∃! g : LevGrp D w0 r, ∀ y, l (levAct g y) = l' y := by sorry
