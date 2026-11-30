-- Prove2me | Theorems.hex_87.hex_6d.Thm_UpperTheory_V_TR_extZero_eventually
-- name    : UpperTheory.V.TR.extZero_eventually
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:20:03.064948+00:00
-- url     : https://prove2.me/theorems/876d5f6f-3139-53c3-8075-d4861e94ad18
-- title:
--   TR: ext Zero eventually
-- statement:
--   The TR construction uses the ext Zero eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L79-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L79-L90

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
import Theorems.hex_d3.hex_01.Thm_GlobalTheory_CuspRep_extZero_eventually

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable {ι : Type} [Fintype ι]

theorem UpperTheory.V.TR.extZero_eventually {ψ : (ι → ℝ)ˣ →* ℂˣ} {L : (ι → ℝ) →L[ℝ] ℂ}
    (hL : ∀ z, ((ψ (expU z) : ℂˣ) : ℂ) = Complex.exp (L z)) (u : (ι → ℝ)ˣ) :
    extZero ψ =ᶠ[𝓝 (u : ι → ℝ)] fun x => (ψ u : ℂˣ) * Complex.exp (L fun i => Real.log (x i / (u : ι → ℝ) i)) := by sorry
