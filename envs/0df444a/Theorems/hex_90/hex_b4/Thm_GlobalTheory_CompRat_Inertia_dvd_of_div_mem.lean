-- Prove2me | Theorems.hex_90.hex_b4.Thm_GlobalTheory_CompRat_Inertia_dvd_of_div_mem
-- name    : GlobalTheory.CompRat.Inertia.dvd_of_div_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:14:44.768675+00:00
-- url     : https://prove2.me/theorems/90b4a0eb-74c8-5953-bab9-9b77fa2dc9cc
-- title:
--   Inertia: dvd of div mem
-- statement:
--   The Inertia construction uses the dvd of div mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixesCurveMulCoprime.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixesCurveMulCoprime.lean#L39-L48

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_d3.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsGrpPullbackOfLattice
import Definitions.hex_af.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRingEquiv
import Definitions.hex_52.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixesCurveMulCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompRat PeriodPair
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.Inertia
open GlobalTheory.CompRat.Weber
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompRat.Inertia.dvd_of_div_mem {L : PeriodPair} (hL : ∀ x, x ∈ L.lattice ↔ ∃ s, x = wC H s) {k : ℕ} (hk : k ≠ 0) {s : ℤ × ℤ}
    (h : wC H s / k ∈ L.lattice) : (k : ℤ) ∣ s.1 ∧ (k : ℤ) ∣ s.2 := by sorry
