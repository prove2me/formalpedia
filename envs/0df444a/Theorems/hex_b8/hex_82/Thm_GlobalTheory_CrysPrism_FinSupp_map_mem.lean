-- Prove2me | Theorems.hex_b8.hex_82.Thm_GlobalTheory_CrysPrism_FinSupp_map_mem
-- name    : GlobalTheory.CrysPrism.FinSupp.map_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:09.961833+00:00
-- url     : https://prove2.me/theorems/b882512a-7a7e-5710-9aa2-724c7a9e26d2
-- title:
--   Fin Supp: map mem
-- statement:
--   The Fin Supp construction uses the map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPowMemFiniteSupportDoublePowerSeries.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPowMemFiniteSupportDoublePowerSeries.lean#L79-L84

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_f3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPowMemFiniteSupportDoublePowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.FinSupp
variable {K : Type} [CommRing K]

theorem GlobalTheory.CrysPrism.FinSupp.map_mem (φ : K⟦X⟧⟦X⟧ →+* K⟦X⟧⟦X⟧) (h1 : ∀ c : K, φ (C (C c)) ∈ fin K)
    (h2 : φ (C X) ∈ fin K) (h3 : φ X ∈ fin K) {F : K⟦X⟧⟦X⟧} (hF : F ∈ fin K) : φ F ∈ fin K := by sorry
