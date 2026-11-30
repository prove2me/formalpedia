-- Prove2me | Theorems.hex_4c.hex_67.Thm_GlobalTheory_LFun_locL_segFam
-- name    : GlobalTheory.LFun.locL_segFam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:52:52.430702+00:00
-- url     : https://prove2.me/theorems/4c6776a8-02ad-528f-9801-314944bea15b
-- title:
--   LFun: loc L seg Fam
-- statement:
--   The LFun construction uses the loc L seg Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L148-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L148-L154

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
variable {K : Type} [Field K] [NumberField K]
variable {T : Set (HeightOneSpectrum (𝓞 K))} {c c' : Fam K} {s : ℂ}

theorem GlobalTheory.LFun.locL_segFam (z : HeightOneSpectrum (𝓞 K) → ℂˣ) (t : ℕ) (w : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    locL (segFam z t) w s = ∏ i ∈ Finset.range t, locL (fun u => {z u}) w (s - ((t : ℂ) - 1) / 2 + i) := by sorry
