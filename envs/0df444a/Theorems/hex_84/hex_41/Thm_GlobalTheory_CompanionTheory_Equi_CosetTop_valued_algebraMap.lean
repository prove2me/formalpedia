-- Prove2me | Theorems.hex_84.hex_41.Thm_GlobalTheory_CompanionTheory_Equi_CosetTop_valued_algebraMap
-- name    : GlobalTheory.CompanionTheory.Equi.CosetTop.valued_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T11:38:37.9712+00:00
-- url     : https://prove2.me/theorems/8441e46a-eb5a-41d2-8f7b-a1dabe2a6f74
-- title:
--   Coset Top: valued algebra Map
-- statement:
--   The Coset Top construction uses the valued algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetUnitIdealIntegral.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetUnitIdealIntegral.lean#L11-L13

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_bb.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetUnitIdealIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.Equi
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Equi GlobalTheory.CompanionTheory.Equi.CosetTop
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.Equi.CosetTop.valued_algebraMap (v : HeightOneSpectrum (𝓞 F)) (z : F) :
    Valued.v (algebraMap F (Fv F v) z) = v.valuation F z := by sorry
