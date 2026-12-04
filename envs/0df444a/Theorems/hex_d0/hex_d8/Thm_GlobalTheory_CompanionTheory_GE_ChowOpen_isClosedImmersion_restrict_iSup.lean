-- Prove2me | Theorems.hex_d0.hex_d8.Thm_GlobalTheory_CompanionTheory_GE_ChowOpen_isClosedImmersion_restrict_iSup
-- name    : GlobalTheory.CompanionTheory.GE.ChowOpen.isClosedImmersion_restrict_iSup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:40:23.338793+00:00
-- url     : https://prove2.me/theorems/d0d88cf6-29cc-593c-8637-6a396c16b233
-- title:
--   Chow Open: is Closed Immersion restrict i Sup
-- statement:
--   The Chow Open construction uses the is Closed Immersion restrict i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChowCoverIntegral.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChowCoverIntegral.lean#L15-L28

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

theorem GlobalTheory.CompanionTheory.GE.ChowOpen.isClosedImmersion_restrict_iSup {T Z : Scheme.{0}} (f : T ⟶ Z) {ι : Type} (V : ι → Z.Opens)
    (h : ∀ i, IsClosedImmersion (f ∣_ V i)) : IsClosedImmersion (f ∣_ (⨆ i, V i)) := by sorry
