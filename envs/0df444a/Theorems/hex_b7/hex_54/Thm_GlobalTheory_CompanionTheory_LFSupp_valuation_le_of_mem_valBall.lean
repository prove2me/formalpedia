-- Prove2me | Theorems.hex_b7.hex_54.Thm_GlobalTheory_CompanionTheory_LFSupp_valuation_le_of_mem_valBall
-- name    : GlobalTheory.CompanionTheory.LFSupp.valuation_le_of_mem_valBall
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:29.566589+00:00
-- url     : https://prove2.me/theorems/b754e89e-0557-5300-aa57-143963d6997a
-- title:
--   LFSupp: valuation le of mem val Ball
-- statement:
--   The LFSupp construction uses the valuation le of mem val Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionSupport.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionSupport.lean#L44-L51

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

theorem GlobalTheory.CompanionTheory.LFSupp.valuation_le_of_mem_valBall {m : ℕ} {x : F}
    (hx : x ∈ valBall F (ord ((GLnLocal.uniformizer F : F) ^ m))) :
    valuation F x ≤ valuation F (GLnLocal.uniformizer F : F) ^ m := by sorry
