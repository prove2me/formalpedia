-- Prove2me | Theorems.hex_70.hex_dc.Thm_GlobalTheory_CompanionTheory_LFCoords_val_inv_uni_dg
-- name    : GlobalTheory.CompanionTheory.LFCoords.val_inv_uni_dg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:17.102223+00:00
-- url     : https://prove2.me/theorems/70dc6797-754a-59cd-a853-8e3afb433129
-- title:
--   LFCoords: val inv uni dg
-- statement:
--   The LFCoords construction uses the val inv uni dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaCoordinatesBoundedRegion.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaCoordinatesBoundedRegion.lean#L87-L96

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFCoords
open Ad3
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFCoords.val_inv_uni_dg (x : F) (a b : Fˣ) :
    (((uni2 x * dg2 a b)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      !![((a⁻¹ : Fˣ) : F), ((a⁻¹ : Fˣ) : F) * -x; 0, ((b⁻¹ : Fˣ) : F)] := by sorry
