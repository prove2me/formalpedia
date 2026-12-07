-- Prove2me | Theorems.hex_6b.hex_93.Thm_GlobalTheory_BKGal_JumpDR_CmpFil_amulL
-- name    : GlobalTheory.BKGal.JumpDR.CmpFil.amulL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:05.440998+00:00
-- url     : https://prove2.me/theorems/6b93d808-20c7-50a3-a4f0-7ad7750b8e0e
-- title:
--   Cmp Fil: amul L
-- statement:
--   The Cmp Fil construction uses the amul L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemCompletionFiltrationIffDeRhamFiltration.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemCompletionFiltrationIffDeRhamFiltration.lean#L49-L53

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdealPowerMembershipDivisible
import Definitions.hex_5c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinMulBijectiveShiftsFiltrationVStatement
import Definitions.hex_f6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEisensteinPowMulPhiMatrixInvAhatStatement
import Definitions.hex_0c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HsumMulEisensteinCompletionPowIntegralStatement
import Definitions.hex_0d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRImageBcrisEqAinfHatCoordinates
import Definitions.hex_a7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBasisImagesBasisBdRplusStatement
import Definitions.hex_64.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCompletionFiltrationIffDeRhamFiltration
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
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.CmpFil
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GlobalTheory.BKGal.JumpDR.CmpFil.amulL {l : ℕ} [Fact l.Prime] {LL : FinExt l} {T : QLat LL} {Pl : LocPrime l} {AI : LocAinf l Pl} {Td : LocTied l Pl AI}
    (A : OD l ↥(OL LL) →+ (T.V ⊗[ℚ_[l]] Pl.R.BdR →+ T.V ⊗[ℚ_[l]] Pl.R.BdR))
    (hA : ∀ (o : ↥(OL LL)) (b : Per.BdRp l) (v : T.V) (c : Pl.R.BdR), A (o ⊗ₜ[ℤ_[l]] b) (v ⊗ₜ[ℚ_[l]] c) = ((o : ↥LL.1) • v) ⊗ₜ[ℚ_[l]] (GlobalTheory.BKGal.JumpDR.cD Td b * c))
    (x y : OD l ↥(OL LL)) (v : T.V ⊗[ℚ_[l]] Pl.R.BdR) : A (x * y) v = A x (A y v) := by sorry
