-- Prove2me | Theorems.hex_92.hex_c8.Thm_GlobalTheory_StdScaleLat_sum_lnGrP_scaled
-- name    : GlobalTheory.StdScaleLat.sum_lnGrP_scaled
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:02:07.466131+00:00
-- url     : https://prove2.me/theorems/92c859e7-3fab-5b54-9c3e-e500ac461e54
-- title:
--   Std Scale Lat: sum ln Gr P scaled
-- statement:
--   The Std Scale Lat construction uses the sum ln Gr P scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledStandardLatticePadicSum.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledStandardLatticePadicSum.lean#L101-L106

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_de.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledStandardLatticePadicSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdScaleLat

theorem GlobalTheory.StdScaleLat.sum_lnGrP_scaled : ∀ (K : Type) [Field K] [NumberField K] (g p : ℕ) [Fact p.Prime] (D : ℕ), 0 < D → ∑ᶠ j : K →+* ℂ_[p], ∑ k : Fin g, lnGrP p j (Submodule.span (𝓞 K) (Set.range fun i : Fin g => (D : K) • (Pi.single i 1 : Fin g → K))) k = g * Module.finrank ℚ K * ((padicValNat p D : ℝ) * Real.log p) := by sorry
