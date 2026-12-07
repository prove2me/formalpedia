-- Prove2me | Theorems.hex_64.hex_b1.Thm_GlobalTheory_CompanionTheory_LFSupp_dg_mul_uni
-- name    : GlobalTheory.CompanionTheory.LFSupp.dg_mul_uni
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:39.634883+00:00
-- url     : https://prove2.me/theorems/64b13c82-7426-5c36-9263-1597e8ff0405
-- title:
--   LFSupp: dg mul uni
-- statement:
--   The LFSupp construction uses the dg mul uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionSupport.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionSupport.lean#L12-L18

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_6f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFSupp
open ValuativeRel NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFSupp.dg_mul_uni (a b : Fˣ) (x z : F) :
    Ad3.dg (a * b) b 1 * Ad3.uni x 0 z =
      Ad3.uni ((a : F) * x) 0 ((b : F) * z) * Ad3.dg (a * b) b 1 := by sorry
