-- Prove2me | Theorems.hex_89.hex_3f.Thm_GlobalTheory_HodgeLogBd_abs_log_grSq_sub_le
-- name    : GlobalTheory.HodgeLogBd.abs_log_grSq_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:54:11.59288+00:00
-- url     : https://prove2.me/theorems/893f3bf7-b26b-5db7-a918-d6cb89ba7371
-- title:
--   Hodge Log Bd: abs log gr Sq sub le
-- statement:
--   The Hodge Log Bd construction uses the abs log gr Sq sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialLogGrowthBound.lean#L24-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialLogGrowthBound.lean#L24-L41

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_63.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBound
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.GradedNorm GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam.Pad
open scoped ComplexOrder
open GlobalTheory GlobalTheory.HodgeLogBd

theorem GlobalTheory.HodgeLogBd.abs_log_grSq_sub_le {m : ℕ} {M M₀ : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosDef) (hM₀ : M₀.PosDef) {r C : ℝ}
    (hr : 0 < r) (h₁ : ∀ v : Fin m → ℂ, r ^ (-C) * (star v ⬝ᵥ M₀ *ᵥ v).re ≤ (star v ⬝ᵥ M *ᵥ v).re)
    (h₂ : ∀ v : Fin m → ℂ, (star v ⬝ᵥ M *ᵥ v).re ≤ r ^ C * (star v ⬝ᵥ M₀ *ᵥ v).re) (i : Fin m) :
    |Real.log (grSq M i) - Real.log (grSq M₀ i)| ≤ C * Real.log r := by sorry
