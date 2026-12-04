-- Prove2me | Theorems.hex_d2.hex_c8.Thm_P2M_GlobalTheory_ExpImage_PolyTaylor_eval__sub_trunc_mem_14d9cfd75b75
-- name    : P2M_GlobalTheory_ExpImage_PolyTaylor_eval__sub_trunc_mem_14d9cfd75b75
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:53:37.928213+00:00
-- url     : https://prove2.me/theorems/d2c8ef52-34a7-5e6f-8399-4f52a0f626d9
-- title:
--   P2 M Global Theory Exp Image Poly Taylor eval  sub trunc mem 14d9cfd75b75: P2 M Global Theory Exp Image Poly Taylor eval  sub trunc mem 14d9cfd75b75
-- statement:
--   The P2 M Global Theory Exp Image Poly Taylor eval  sub trunc mem 14d9cfd75b75 construction uses the P2 M Global Theory Exp Image Poly Taylor eval  sub trunc mem 14d9cfd75b75 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PolynomialTeichmullerRootTaylorModFil.lean#L36-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PolynomialTeichmullerRootTaylorModFil.lean#L36-L62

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

theorem P2M_GlobalTheory_ExpImage_PolyTaylor_eval__sub_trunc_mem_14d9cfd75b75 (φ : R →+* P.R.BdR) (hφ : ∀ x, φ x ∈ FilB P 0) {τ : P.R.BdR}
    (hτ : τ ∈ FilB P 1) (m : ℕ) (E : PowerSeries R) {v : P.R.BdR} (hv : v ∈ FilB P 0)
    (hE : v - (E.trunc m).eval₂ φ τ ∈ FilB P (m : ℤ)) (p : Polynomial R) :
    p.eval₂ φ v - ((Polynomial.aeval E p).trunc m).eval₂ φ τ ∈ FilB P (m : ℤ) := by sorry

alias «GlobalTheory».«ExpImage».«PolyTaylor».«eval₂_sub_trunc_mem» := P2M_GlobalTheory_ExpImage_PolyTaylor_eval__sub_trunc_mem_14d9cfd75b75
