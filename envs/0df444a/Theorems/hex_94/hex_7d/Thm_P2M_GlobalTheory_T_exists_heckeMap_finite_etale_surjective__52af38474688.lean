-- Prove2me | Theorems.hex_94.hex_7d.Thm_P2M_GlobalTheory_T_exists_heckeMap_finite_etale_surjective__52af38474688
-- name    : P2M_GlobalTheory_T_exists_heckeMap_finite_etale_surjective__52af38474688
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T07:25:34.42718+00:00
-- url     : https://prove2.me/theorems/947d31ed-6a39-51b4-aa3d-f631dee3f4b7
-- title:
--   P2 M Global Theory T exists hecke Map finite etale surjective  52af38474688: P2 M Global Theory T exists hecke Map finite etale surjective  52af38474688
-- statement:
--   The P2 M Global Theory T exists hecke Map finite etale surjective  52af38474688 construction uses the P2 M Global Theory T exists hecke Map finite etale surjective  52af38474688 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeMapFiniteEtaleSurjectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeMapFiniteEtaleSurjectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapFiniteEtaleSurjective
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_61.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapFiniteEtaleSurjectiveStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_heckeMap_finite_etale_surjective__52af38474688 : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (g : D.La →ₗ[D.O] D.La) (c k N : ℕ), c.Coprime p → k.Coprime p → 3 ≤ N → N.Coprime p → (∀ x y, D.EF (g x) (g y) = c * D.EF x y) → (∀ x, ∃ y, g y = k • x) → c ∣ k ^ 2 → ∀ (M : Model b N) (M' : Model b (N * k)), ∃ π : M'.X ⟶ M.X, IsHeckeMap g c k N M.toRepFam M'.toRepFam π ∧ IsFinite π ∧ Etale π ∧ Surjective π := by sorry

alias «GlobalTheory».«T».«exists_heckeMap_finite_etale_surjective'» := P2M_GlobalTheory_T_exists_heckeMap_finite_etale_surjective__52af38474688
