-- Prove2me | Theorems.hex_af.hex_db.Thm_GlobalTheory_UPel_HT_Hecke_exists_heckeMap_finite_etale_surjective
-- name    : GlobalTheory.UPel.HT.Hecke.exists_heckeMap_finite_etale_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T07:21:49.90834+00:00
-- url     : https://prove2.me/theorems/afdbf31b-555e-5a41-b87a-16bb86415d5f
-- title:
--   Hecke: exists hecke Map finite etale surjective
-- statement:
--   The Hecke construction uses the exists hecke Map finite etale surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeMapFiniteEtaleSurjective.lean#L25-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeMapFiniteEtaleSurjective.lean#L25-L72

import Mathlib
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonemptyStatement
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjointPrimeToPSimilitudeStatement
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapHarrisTaylorIntegralModelsStatement
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLevelForgettingFiniteEtaleSurjectiveStatement
import Definitions.hex_0f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorHeckeMapCompEqForgetLevelStatement
import Definitions.hex_be.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfCompEtaleSameRelativeDimensionStatement
import Definitions.hex_a0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIsFiniteOfCompEtaleSurjectiveStatement
import Definitions.hex_6c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapFiniteEtaleSurjective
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
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke

theorem GlobalTheory.UPel.HT.Hecke.exists_heckeMap_finite_etale_surjective : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (g : D.La →ₗ[D.O] D.La) (c k N : ℕ), c.Coprime p → k.Coprime p → 3 ≤ N → N.Coprime p → (∀ x y, D.EF (g x) (g y) = c * D.EF x y) → (∀ x, ∃ y, g y = k • x) → c ∣ k ^ 2 → ∀ (M : Model b N) (M' : Model b (N * k)), ∃ π : M'.X ⟶ M.X, IsHeckeMap g c k N M.toRepFam M'.toRepFam π ∧ IsFinite π ∧ Etale π ∧ Surjective π := by sorry
