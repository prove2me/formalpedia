-- Prove2me | Theorems.hex_a0.hex_12.Thm_GlobalTheory_CompanionTheory_WhittakerIwasawa_diagonal_mul_unipotent
-- name    : GlobalTheory.CompanionTheory.WhittakerIwasawa.diagonal_mul_unipotent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:08.315165+00:00
-- url     : https://prove2.me/theorems/a012059b-877d-526f-b921-3d2bd6ad9848
-- title:
--   Whittaker Iwasawa: diagonal mul unipotent
-- statement:
--   The Whittaker Iwasawa construction uses the diagonal mul unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerIwasawaGrowthBound.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerIwasawaGrowthBound.lean#L9-L15

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_b3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerIwasawaGrowthBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerIwasawa

theorem GlobalTheory.CompanionTheory.WhittakerIwasawa.diagonal_mul_unipotent {F : Type} [Field F] (t₁ t₂ : Fˣ) (x : F) :
    Ad3.dg2 t₁ t₂ * Ad3.uni2 x =
      Ad3.uni2 ((t₁ : F) * x * ((t₂⁻¹ : Fˣ) : F)) * Ad3.dg2 t₁ t₂ := by sorry
