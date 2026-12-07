-- Prove2me | Theorems.hex_a0.hex_2c.Thm_GlobalTheory_CompanionTheory_GamEquiv_ord_pow_nat
-- name    : GlobalTheory.CompanionTheory.GamEquiv.ord_pow_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:16.789011+00:00
-- url     : https://prove2.me/theorems/a02cff82-72b9-5b95-b740-5aa41bb7e9b6
-- title:
--   Gam Equiv: ord pow nat
-- statement:
--   The Gam Equiv construction uses the ord pow nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GammaFactorTransportRingEquiv.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GammaFactorTransportRingEquiv.lean#L13-L16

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

theorem GlobalTheory.CompanionTheory.GamEquiv.ord_pow_nat {x : F} (hx : x ≠ 0) (n : ℕ) : ord (x ^ n) = n * ord x := by sorry
