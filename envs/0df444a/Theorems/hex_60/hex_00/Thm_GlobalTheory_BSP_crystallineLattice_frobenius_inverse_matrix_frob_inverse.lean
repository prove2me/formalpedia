-- Prove2me | Theorems.hex_60.hex_00.Thm_GlobalTheory_BSP_crystallineLattice_frobenius_inverse_matrix_frob_inverse
-- name    : GlobalTheory.BSP.crystallineLattice_frobenius_inverse_matrix.frob_inverse
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:30:50.273286+00:00
-- url     : https://prove2.me/theorems/6000660d-1f84-5fc0-a859-667d8948613f
-- title:
--   crystalline Lattice frobenius inverse matrix: frob inverse
-- statement:
--   The crystalline Lattice frobenius inverse matrix construction uses the frob inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineLatticeFrobeniusInverseMatrix.lean#L14-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineLatticeFrobeniusInverseMatrix.lean#L14-L39

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinAinfDiscIsDomainNormBoundsStatement
import Definitions.hex_1e.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineDiscPeriodsFrobeniusEqMulStatement
import Definitions.hex_33.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPeriodIsUnitWittTiltAndNeZeroStatement
import Definitions.hex_6b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeFrobeniusInverseMatrix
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
open Matrix
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.crystallineLattice_frobenius_inverse_matrix

theorem GlobalTheory.BSP.crystallineLattice_frobenius_inverse_matrix.frob_inverse {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (Φ : R →+* R)
    (W W' B : Matrix (Fin d) (Fin d) R) (t e lam : R) (ht : t ≠ 0)
    (hW : W * W' = t • (1 : Matrix (Fin d) (Fin d) R)) (hB : lam • W.map Φ = W * B) (hΦ : Φ t = e * t) :
    B * W'.map Φ = (lam * e) • W' := by sorry
