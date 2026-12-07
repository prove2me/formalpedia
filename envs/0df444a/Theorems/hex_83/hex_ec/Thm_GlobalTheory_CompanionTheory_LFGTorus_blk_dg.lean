-- Prove2me | Theorems.hex_83.hex_ec.Thm_GlobalTheory_CompanionTheory_LFGTorus_blk_dg
-- name    : GlobalTheory.CompanionTheory.LFGTorus.blk_dg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:28.613742+00:00
-- url     : https://prove2.me/theorems/83ec7625-0f2b-5a16-b45a-8d6f0c228881
-- title:
--   LFGTorus: blk dg
-- statement:
--   The LFGTorus construction uses the blk dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalTorusIntegralIdentity.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalTorusIntegralIdentity.lean#L30-L35

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_98.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalTorusIntegralIdentity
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
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFGTorus
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFGTorus.blk_dg (h : Matrix (Fin 2) (Fin 2) F) (t₁ t₂ : Fˣ) (x : Fin 2 → F) :
    h * blk x * ((dg t₁ t₂ 1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      col3 (h * ((dg2 t₁ t₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) (h *ᵥ x) := by sorry
