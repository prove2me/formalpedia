-- Prove2me | Theorems.hex_63.hex_60.Thm_GlobalTheory_CompanionTheory_GE_ChowOpen_exists_image_open
-- name    : GlobalTheory.CompanionTheory.GE.ChowOpen.exists_image_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:41:08.86081+00:00
-- url     : https://prove2.me/theorems/636042c7-82dd-53a1-95e1-accb6a6938a4
-- title:
--   Chow Open: exists image open
-- statement:
--   The Chow Open construction uses the exists image open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChowCoverIntegral.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChowCoverIntegral.lean#L30-L38

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_55.hex_4c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ExistsChow
import Definitions.hex_52.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChowCoverIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
  TopologicalSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.ChowOpen

theorem GlobalTheory.CompanionTheory.GE.ChowOpen.exists_image_open {T Z : Scheme.{0}} (f : T ⟶ Z) [QuasiCompact f] (S : Z.Opens)
    [IsClosedImmersion (f ∣_ S)] (hS : f ⁻¹ᵁ S = ⊤) :
    ∃ (O : f.image.Opens) (φ : O.toScheme ⟶ T), IsIso φ ∧ φ ≫ f = O.ι ≫ f.imageι := by sorry
