-- Prove2me | Theorems.hex_d2.hex_be.Thm_GlobalTheory_UnitaryBC_embU_commute
-- name    : GlobalTheory.UnitaryBC.embU_commute
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:39.443131+00:00
-- url     : https://prove2.me/theorems/d2bec66b-559b-5390-9da9-b0106e324553
-- title:
--   Unitary BC: emb U commute
-- statement:
--   The Unitary BC construction uses the emb U commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CommuteUnitaryArchimedeanPointsDistinctPlaces.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CommuteUnitaryArchimedeanPointsDistinctPlaces.lean#L29-L44

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_8e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteUnitaryArchimedeanPointsDistinctPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open GlobalTheory GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.UnitaryBC.embU_commute (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (τ τ' : E →+* ℂ)
    (hne : InfinitePlace.mk τ ≠ InfinitePlace.mk τ') : ∀ x ∈ embU n τ, ∀ y ∈ embU n τ', Commute x y := by sorry
