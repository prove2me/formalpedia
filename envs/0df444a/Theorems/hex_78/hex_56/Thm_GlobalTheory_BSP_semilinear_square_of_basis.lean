-- Prove2me | Theorems.hex_78.hex_56.Thm_GlobalTheory_BSP_semilinear_square_of_basis
-- name    : GlobalTheory.BSP.semilinear_square_of_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:02:46.455512+00:00
-- url     : https://prove2.me/theorems/78567c21-0e2d-580a-bca7-c8edf78d8956
-- title:
--   BSP: semilinear square of basis
-- statement:
--   The BSP construction uses the semilinear square of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFCrystalHomOfEquivariantEtaleMapAinf.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFCrystalHomOfEquivariantEtaleMapAinf.lean#L17-L21

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_35.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinDatumStatement
import Definitions.hex_7b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFramedStratifiedCrystalBasisStatement
import Definitions.hex_97.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFCrystalHomOfStratifiedPhiModuleHomStatement
import Definitions.hex_ec.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStratifiedPhiModuleHomOfGaloisEquivariantStatement
import Definitions.hex_e9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivariantLatticeMatrixOverBreuilKisinStatement
import Definitions.hex_30.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemilinearBaseChangeExistsBasisEqImageOfBasisStatement
import Definitions.hex_8d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFramedMatricesOfEtaleRealisationStatement
import Definitions.hex_3b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFCrystalHomOfEquivariantEtaleMapAinf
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
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.semilinear_square_of_basis {A B N N' Q Q' ι : Type} [CommRing A] [CommRing B] [AddCommGroup N]
    [Module A N] [AddCommGroup N'] [Module A N'] [AddCommGroup Q] [Module B Q] [AddCommGroup Q'] [Module B Q']
    {c : A →+* B} (β : Module.Basis ι A N) (w : N →ₗ[A] N') (j : N →ₛₗ[c] Q) (j' : N' →ₛₗ[c] Q')
    (G : Q →ₗ[B] Q') (h : ∀ k, j' (w (β k)) = G (j (β k))) (x : N) : j' (w x) = G (j x) := by sorry
