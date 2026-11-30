-- Prove2me | Theorems.hex_da.hex_bb.Thm_GlobalTheory_LFun_Bounded_norm_le
-- name    : GlobalTheory.LFun.Bounded.norm_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:47:05.81384+00:00
-- url     : https://prove2.me/theorems/dabb1dfd-3830-53fd-8ebf-3219e8433e75
-- title:
--   Bounded: norm le
-- statement:
--   The Bounded construction uses the norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L205-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L205-L211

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

theorem GlobalTheory.LFun.Bounded.norm_le {r : ℕ} {κ σ : ℝ} (h : Bounded T c r κ) (hs : σ ≤ s.re) {w : HeightOneSpectrum (𝓞 K)}
    (hw : w ∉ T) {b : ℂˣ} (hb : b ∈ c w) :
    ‖(b : ℂ) * npow w (-s)‖ ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-(σ - κ)) := by sorry
