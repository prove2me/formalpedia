-- Prove2me | Theorems.hex_7b.hex_b2.Thm_GlobalTheory_UnitaryBC_Model_inf_of_isBaseChange
-- name    : GlobalTheory.UnitaryBC.Model.inf_of_isBaseChange
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:10:30.850222+00:00
-- url     : https://prove2.me/theorems/7bb28753-7b11-5fee-8ae2-b5513bb6035a
-- title:
--   Model: inf of is Base Change
-- statement:
--   The Model construction uses the inf of is Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/InfOfIsBaseChange.lean#L283-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/InfOfIsBaseChange.lean#L283-L286

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_44.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__InfOfIsBaseChange_9978331559b55c47
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.Model
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.UnitaryBC.Model.inf_of_isBaseChange {c : ℕ} {N : Fin c → ℕ} {h : ∑ i, N i = 1} {V σ m}
    (H : IsBaseChange (constU E 1) h V σ m) (τ : E →+* ℂ) : ∑ i, m i τ = {0} := by sorry
