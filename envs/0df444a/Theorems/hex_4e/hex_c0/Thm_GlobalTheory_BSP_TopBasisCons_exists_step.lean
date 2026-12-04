-- Prove2me | Theorems.hex_4e.hex_c0.Thm_GlobalTheory_BSP_TopBasisCons_exists_step
-- name    : GlobalTheory.BSP.TopBasisCons.exists_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:03.870296+00:00
-- url     : https://prove2.me/theorems/4ec0988b-e512-535d-b308-2d9dfb637a29
-- title:
--   Top Basis Cons: exists step
-- statement:
--   The Top Basis Cons construction uses the exists step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdicTopologicalBasisOfSpanOfStrict.lean#L98-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdicTopologicalBasisOfSpanOfStrict.lean#L98-L130

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_3c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicTopologicalBasisOfSpanOfStrict
import Theorems.hex_cf.hex_7f.Thm_GlobalTheory_ExpImage_Solv_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.TopBasisCons
variable {S A : Type} [CommRing S] [CommRing A] {s : S →+* A} {I : Ideal S} {ι : Type} {b : ι → A}

theorem GlobalTheory.BSP.TopBasisCons.exists_step (hsp : ∀ x : A, ∃ a : ι →₀ S, x - a.sum (fun i y => s y * b i) ∈ I.map s) (n : ℕ) (y : A)
    (hy : y ∈ (I ^ n).map s) : ∃ a : ι →₀ S, (∀ i, a i ∈ I ^ n) ∧
      y - a.sum (fun i c => s c * b i) ∈ (I ^ (n + 1)).map s := by sorry
