-- Prove2me | Theorems.hex_5a.hex_76.Thm_GlobalTheory_CompanionTheory_GamEquiv_ord_pos_iff_tendsto
-- name    : GlobalTheory.CompanionTheory.GamEquiv.ord_pos_iff_tendsto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:18.475996+00:00
-- url     : https://prove2.me/theorems/5a76c650-ab87-5beb-b9e1-ce20f31f4f81
-- title:
--   Gam Equiv: ord pos iff tendsto
-- statement:
--   The Gam Equiv construction uses the ord pos iff tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GammaFactorTransportRingEquiv.lean#L22-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GammaFactorTransportRingEquiv.lean#L22-L41

import Mathlib
import Definitions.hex_12.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_LocalFunctionalEquationFinite
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel Topology NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GamEquiv
variable {F F' : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']

theorem GlobalTheory.CompanionTheory.GamEquiv.ord_pos_iff_tendsto {x : F} (hx : x ≠ 0) :
    0 < ord x ↔ Filter.Tendsto (fun n : ℕ => x ^ n) Filter.atTop (𝓝 0) := by sorry
