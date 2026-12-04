-- Prove2me | Theorems.hex_7b.hex_b3.Thm_P2M_CompanionTheory_RgExh_Hk_UnitB_Om__CH_8a5a9191b156
-- name    : P2M_CompanionTheory_RgExh_Hk_UnitB_Om__CH_8a5a9191b156
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:29:52.787868+00:00
-- url     : https://prove2.me/theorems/7bb3b4e9-928c-590f-8d7a-44189d5e6543
-- title:
--   P2 M Companion Theory Rg Exh Hk Unit B Om  CH 8a5a9191b156: P2 M Companion Theory Rg Exh Hk Unit B Om  CH 8a5a9191b156
-- statement:
--   The P2 M Companion Theory Rg Exh Hk Unit B Om  CH 8a5a9191b156 construction uses the P2 M Companion Theory Rg Exh Hk Unit B Om  CH 8a5a9191b156 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/HeckeAlgebraActions/HeckeUnits/Unitarity.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/HeckeAlgebraActions/HeckeUnits/Unitarity.lean#L16-L28

import Definitions.hex_5f.hex_2b.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeUnitTensors_OmegaProjectionScalarCharacter
import Definitions.hex_01.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeDualityFactsStatement
import Definitions.hex_c2.hex_67.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeUnits_Unitarity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Hk CompanionTheory.RgExh.Hk.UnitB
open Formalism.REAL (qdet GlRel)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh CompanionTheory.RgExh.Hk.UnitPf
variable {m : ℕ} {X : GMod (m + 1)} {χ : Fin (m + 1) → ℂ} {s : Fin (m + 1)}

theorem P2M_CompanionTheory_RgExh_Hk_UnitB_Om__CH_8a5a9191b156 (K : ℕ)
    (hK : ((List.ofFn fun t : Fin (m + 1) =>
      omD X - (-χ t - cn (m + 1)) • (1 : Module.End ℂ (Fin (m + 1) → X.V))).prod) ^ K = 0) :
    ((List.ofFn fun t : Fin (m + 1) =>
      Om' X - (-χ t - cn (m + 1)) • (1 : Module.End ℂ (Fin (m + 1) → Fin (m + 1) → X.V))).prod) ^ K = 0 := by sorry

alias «CompanionTheory».«RgExh».«Hk».«UnitB».«Om'_CH» := P2M_CompanionTheory_RgExh_Hk_UnitB_Om__CH_8a5a9191b156
