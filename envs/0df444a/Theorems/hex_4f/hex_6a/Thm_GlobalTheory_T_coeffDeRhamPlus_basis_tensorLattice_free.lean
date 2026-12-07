-- Prove2me | Theorems.hex_4f.hex_6a.Thm_GlobalTheory_T_coeffDeRhamPlus_basis_tensorLattice_free
-- name    : GlobalTheory.T.coeffDeRhamPlus_basis_tensorLattice_free
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:30:05.140198+00:00
-- url     : https://prove2.me/theorems/4f6aa05d-c6fb-5d99-b149-e5ed2d135b25
-- title:
--   T: coeff De Rham Plus basis tensor Lattice free
-- statement:
--   The T construction uses the coeff De Rham Plus basis tensor Lattice free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDeRhamPlusBasisTensorLatticeFree.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDeRhamPlusBasisTensorLatticeFree.lean#L8-L13

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_f9.hex_61.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_LinearIndependentQlProductBasisOfZlLattice
import Definitions.hex_d5.hex_18.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_LatticeActionMemFilZeroDeRham
import Definitions.hex_c0.hex_fa.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsBdRPlusCoeffsOfMemFilZeroDeRham
import Definitions.hex_95.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusBasisTensorLatticeFree
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per

theorem GlobalTheory.T.coeffDeRhamPlus_basis_tensorLattice_free : ∀ (l : ℕ) [Fact l.Prime] (LL : FinExt l) (T : QLat LL) (Pl : LocPrime l) (AI : LocAinf l Pl) (Td : LocTied l Pl AI) (act : OD l ↥(OL LL) →+ (T.V ⊗[ℚ_[l]] Pl.R.BdR →+ T.V ⊗[ℚ_[l]] Pl.R.BdR)), (∀ (o : ↥(OL LL)) (b : Per.BdRp l) (v : T.V) (c : Pl.R.BdR), act (o ⊗ₜ[ℤ_[l]] b) (v ⊗ₜ[ℚ_[l]] c) = ((o : ↥LL.1) • v) ⊗ₜ[ℚ_[l]] (GlobalTheory.BKGal.JumpDR.cD Td b * c)) → ∀ (κ : Type) [Fintype κ] (b : Module.Basis κ ↥(OL LL) ↥T.L.T), (∀ v : T.V ⊗[ℚ_[l]] Pl.R.BdR, v ∈ FilV (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) (LL := ↥LL.1) (V := T.V) (0) ↔ ∃ d : κ → OD l ↥(OL LL), v = ∑ k, act (d k) (((b k : ↥T.L.T) : T.V) ⊗ₜ[ℚ_[l]] (1 : Pl.R.BdR))) ∧ ∀ d : κ → OD l ↥(OL LL), ∑ k, act (d k) (((b k : ↥T.L.T) : T.V) ⊗ₜ[ℚ_[l]] (1 : Pl.R.BdR)) = 0 → ∀ k, d k = 0 := by sorry
