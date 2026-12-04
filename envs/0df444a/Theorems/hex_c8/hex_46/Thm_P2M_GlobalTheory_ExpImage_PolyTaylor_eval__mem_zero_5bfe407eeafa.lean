-- Prove2me | Theorems.hex_c8.hex_46.Thm_P2M_GlobalTheory_ExpImage_PolyTaylor_eval__mem_zero_5bfe407eeafa
-- name    : P2M_GlobalTheory_ExpImage_PolyTaylor_eval__mem_zero_5bfe407eeafa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:11:09.423489+00:00
-- url     : https://prove2.me/theorems/c8460b51-744b-5b1e-be5e-12adccd2b18b
-- title:
--   P2 M Global Theory Exp Image Poly Taylor eval  mem zero 5bfe407eeafa: P2 M Global Theory Exp Image Poly Taylor eval  mem zero 5bfe407eeafa
-- statement:
--   The P2 M Global Theory Exp Image Poly Taylor eval  mem zero 5bfe407eeafa construction uses the P2 M Global Theory Exp Image Poly Taylor eval  mem zero 5bfe407eeafa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PolynomialTeichmullerRootTaylorModFil.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PolynomialTeichmullerRootTaylorModFil.lean#L15-L18

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerEpsilonRootPowSubZetaExpMemFiltrationStatement
import Definitions.hex_8f.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolynomialTeichmullerRootTaylorModFil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.ExpImage GlobalTheory.ExpImage.PolyTaylor
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {R : Type*} [CommRing R]

theorem P2M_GlobalTheory_ExpImage_PolyTaylor_eval__mem_zero_5bfe407eeafa (φ : R →+* P.R.BdR) (hφ : ∀ x, φ x ∈ FilB P 0) {τ : P.R.BdR}
    (hτ : τ ∈ FilB P 0) (q : Polynomial R) : q.eval₂ φ τ ∈ FilB P 0 := by sorry

alias «GlobalTheory».«ExpImage».«PolyTaylor».«eval₂_mem_zero» := P2M_GlobalTheory_ExpImage_PolyTaylor_eval__mem_zero_5bfe407eeafa
