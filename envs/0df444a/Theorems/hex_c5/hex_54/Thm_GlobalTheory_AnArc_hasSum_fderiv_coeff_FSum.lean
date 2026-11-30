-- Prove2me | Theorems.hex_c5.hex_54.Thm_GlobalTheory_AnArc_hasSum_fderiv_coeff_FSum
-- name    : GlobalTheory.AnArc.hasSum_fderiv_coeff_FSum
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:26:34.963935+00:00
-- url     : https://prove2.me/theorems/c5543966-f037-4b7e-b391-88622f9e5467
-- title:
--   An Arc: has Sum fderiv coeff FSum
-- statement:
--   The An Arc construction uses the has Sum fderiv coeff FSum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HasSumLocallyUniformlyOnTerm.lean#L393-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HasSumLocallyUniformlyOnTerm.lean#L393-L399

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

theorem GlobalTheory.AnArc.hasSum_fderiv_coeff_FSum (h : th ∈ A.Theta j α) {w : ℂ} (hw : T₀ < w.im) (v v₀ : A.V) :
    HasSum (fun n : ℤ => fderiv ℂ (fun v => (A.FSum j α th v).coeff n) v v₀ * eTwoPi w ^ n)
      (fderiv ℂ (A.Sum j α th w) v v₀) := by sorry
