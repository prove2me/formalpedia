-- Prove2me | Theorems.hex_da.hex_a4.Thm_GlobalTheory_CompanionTheory_RgStart_scalar_of_commute
-- name    : GlobalTheory.CompanionTheory.RgStart.scalar_of_commute
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:52:17.523821+00:00
-- url     : https://prove2.me/theorems/daa49f2e-4c72-56a0-acf6-85714c0a0df6
-- title:
--   Rg Start: scalar of commute
-- statement:
--   The Rg Start construction uses the scalar of commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ScalarOfCommute.lean#L105-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ScalarOfCommute.lean#L105-L146

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_9a.hex_0b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_d3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteModuleIrreducibleOfIrreducibleUnitaryRep
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_05.hex_4a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ScalarOfCommute
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStart
open Formalism.REAL (GlRel KHighest IsWeight qdet)
open CompanionTheory.D.LK (IsKMod)
open CompanionTheory.RgExh
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}

theorem GlobalTheory.CompanionTheory.RgStart.scalar_of_commute [Nontrivial H] (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ)
    (hirr : Formalism.MainNotions.S.IsIrredOn (Formalism.MainNotions.S.UJset ε) σ) (hK : IsKMod ε σ D E)
    (T : Module.End ℂ D) (hT : ∀ a b, T * E a b = E a b * T) :
    ∃ c : ℂ, T = c • (1 : Module.End ℂ D) := by sorry
