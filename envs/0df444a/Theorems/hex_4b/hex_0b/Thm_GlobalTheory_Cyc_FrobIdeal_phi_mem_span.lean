-- Prove2me | Theorems.hex_4b.hex_0b.Thm_GlobalTheory_Cyc_FrobIdeal_phi_mem_span
-- name    : GlobalTheory.Cyc.FrobIdeal.phi_mem_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:34:03.352635+00:00
-- url     : https://prove2.me/theorems/4b0bbf23-364d-5914-8965-16939ba143e1
-- title:
--   Frob Ideal: phi mem span
-- statement:
--   The Frob Ideal construction uses the phi mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XXPowMemOfQQPowMulMemMapPhi.lean#L51-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XXPowMemOfQQPowMulMemMapPhi.lean#L51-L72

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFreeStatement
import Definitions.hex_34.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XXPowMemOfQQPowMulMemMapPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FrobIdeal

theorem GlobalTheory.Cyc.FrobIdeal.phi_mem_span (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (ϖ : O)
    (hϖ : ϖ ∣ (l : O)) (N : ℕ) (hN : 1 ≤ N) {y : PowerSeries O}
    (hy : y ∈ Ideal.span {PowerSeries.C ϖ, PowerSeries.X ^ N}) :
    phi l O y ∈ Ideal.span {PowerSeries.C ϖ, PowerSeries.X ^ (N + 1)} := by sorry
