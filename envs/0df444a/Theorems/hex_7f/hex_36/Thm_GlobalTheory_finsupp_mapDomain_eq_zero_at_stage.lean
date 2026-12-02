-- Prove2me | Theorems.hex_7f.hex_36.Thm_GlobalTheory_finsupp_mapDomain_eq_zero_at_stage
-- name    : GlobalTheory.finsupp_mapDomain_eq_zero_at_stage
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:24:43.994239+00:00
-- url     : https://prove2.me/theorems/7f36a0c9-fca6-5fb5-8f0d-585cc41a31d8
-- title:
--   Global Theory: finsupp map Domain eq zero at stage
-- statement:
--   The Global Theory construction uses the finsupp map Domain eq zero at stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsuppMapDomainEqZeroAtFilteredStage.lean#L32-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsuppMapDomainEqZeroAtFilteredStage.lean#L32-L58

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_5c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsuppMapDomainEqZeroAtFilteredStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory

theorem GlobalTheory.finsupp_mapDomain_eq_zero_at_stage (Λ : Type 1) [AddCommGroup Λ] (J : Type)
    [SmallCategory J] [IsFiltered J] (P : J ⥤ Type) (Q : Type) (ι : ∀ j, P.obj j → Q)
    (hcompat : ∀ (j k : J) (f : j ⟶ k) (x : P.obj j), ι k (P.map f x) = ι j x)
    (hinj : ∀ j (x y : P.obj j), ι j x = ι j y → ∃ (k : J) (f : j ⟶ k), P.map f x = P.map f y)
    (j : J) (x : P.obj j →₀ Λ) (hx : Finsupp.mapDomain (ι j) x = 0) :
    ∃ (k : J) (f : j ⟶ k), Finsupp.mapDomain (P.map f) x = 0 := by sorry
