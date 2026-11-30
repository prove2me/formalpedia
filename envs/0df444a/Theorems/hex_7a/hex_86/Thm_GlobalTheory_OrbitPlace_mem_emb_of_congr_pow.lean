-- Prove2me | Theorems.hex_7a.hex_86.Thm_GlobalTheory_OrbitPlace_mem_emb_of_congr_pow
-- name    : GlobalTheory.OrbitPlace.mem_emb_of_congr_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:09:04.886501+00:00
-- url     : https://prove2.me/theorems/7a862f12-c7b6-587c-9ff1-97f36a04eb1d
-- title:
--   Orbit Place: mem emb of congr pow
-- statement:
--   The Orbit Place construction uses the mem emb of congr pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPlaceUOfFrobeniusOrbit.lean#L18-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPlaceUOfFrobeniusOrbit.lean#L18-L42

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_f4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CardOrthogonalIdempotentsLeNcardPrimesOver
import Definitions.hex_6c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdempotentEmbeddingsCard
import Definitions.hex_48.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPrimitiveIdempotentMapEqOne
import Definitions.hex_31.hex_05.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPowOfFiniteField
import Definitions.hex_81.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EmbeddingsCongruentEq
import Definitions.hex_51.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TauBasisUnitDeterminant
import Definitions.hex_70.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPlaceUOfFrobeniusOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.OrbitPlace
open ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs

theorem GlobalTheory.OrbitPlace.mem_emb_of_congr_pow (A : Type) [CommRing A] (p : ℕ) [Fact p.Prime] (O : Type)
    [CommRing O] [IsLocalRing O] [Algebra ℤ_[p] O] (hp : ¬ IsUnit (p : O))
    (e : ℤ_[p] ⊗[ℤ] A) (he : e * e = e) (σ σ' : A →+* O)
    (h : ∀ x, σ' x - σ x ^ p ∈ IsLocalRing.maximalIdeal O) (hσ : σ ∈ Emb (O := O) e) :
    σ' ∈ Emb (O := O) e := by sorry
