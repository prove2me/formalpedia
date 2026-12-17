-- Prove2me | Theorems.hex_b3.hex_3a.Thm_GlobalTheory_CovHtCmp_le_vLa_of_pow_dvd
-- name    : GlobalTheory.CovHtCmp.le_vLa_of_pow_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:50:02.301895+00:00
-- url     : https://prove2.me/theorems/b33a294d-fc08-5fa8-b0b7-287e90350ff3
-- title:
--   Cov Ht Cmp: le v La of pow dvd
-- statement:
--   The Cov Ht Cmp construction uses the le v La of pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbsEntrySumNonneg.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbsEntrySumNonneg.lean#L30-L37

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_2d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEltPrescribedValuationsBalancedArchimedeanStatement
import Definitions.hex_06.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightAbsEntrySumNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.CovHtCmp
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CovHtCmp.le_vLa_of_pow_dvd (la : HeightOneSpectrum (𝓞 K)) {p n N : ℕ} (hN : N ≠ 0) (h : p ^ n ∣ N) :
    n * vLa la (p : K) ≤ vLa la (N : K) := by sorry
