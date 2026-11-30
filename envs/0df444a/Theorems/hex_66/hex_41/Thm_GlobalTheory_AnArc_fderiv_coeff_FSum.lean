-- Prove2me | Theorems.hex_66.hex_41.Thm_GlobalTheory_AnArc_fderiv_coeff_FSum
-- name    : GlobalTheory.AnArc.fderiv_coeff_FSum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T10:57:17.009719+00:00
-- url     : https://prove2.me/theorems/6641790c-a444-44af-b22f-f4a8ff64e67c
-- title:
--   An Arc: fderiv coeff FSum
-- statement:
--   The An Arc construction uses the fderiv coeff FSum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HasSumLocallyUniformlyOnTerm.lean#L377-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HasSumLocallyUniformlyOnTerm.lean#L377-L380

import Mathlib
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_a2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SummableExpNegSumAbs
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi)
open GlobalTheory.AnArc
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)
variable {A} {T₀ : ℝ} (hT : A.IsConvLine T₀) {j : ℕ} {α : A.X} {th : (Fin A.gB → ℂ) → ℂ}
include hT
variable [NeZero j]
omit hT

theorem GlobalTheory.AnArc.fderiv_coeff_FSum (h : Differentiable ℂ th) (n : ℤ) (v v₀ : A.V) :
    fderiv ℂ (fun v => (A.FSum j α th v).coeff n) v v₀ = ∑ μ ∈ A.level j α n, fderiv ℂ (A.term j α th μ) v v₀ := by sorry
