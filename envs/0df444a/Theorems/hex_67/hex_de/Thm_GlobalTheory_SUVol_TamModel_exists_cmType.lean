-- Prove2me | Theorems.hex_67.hex_de.Thm_GlobalTheory_SUVol_TamModel_exists_cmType
-- name    : GlobalTheory.SUVol.TamModel.exists_cmType
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:43:48.555711+00:00
-- url     : https://prove2.me/theorems/67de877e-190b-50ca-aed3-ebab1a4af1cd
-- title:
--   Tam Model: exists cm Type
-- statement:
--   The Tam Model construction uses the exists cm Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/NotIsSRepsEmpty.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/NotIsSRepsEmpty.lean#L63-L69

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_39.hex_b7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PosOfTorusNoLe
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
import Definitions.hex_2a.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
import Theorems.hex_12.hex_24.Thm_Formalism_Q3_TypesB_exists_cmType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.TamModel
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.UCls.Model GlobalTheory.SUVol
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Up.Definite
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (E)

theorem GlobalTheory.SUVol.TamModel.exists_cmType : ∃ Ψ : Finset (E →+* ℂ), ∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ := by sorry
