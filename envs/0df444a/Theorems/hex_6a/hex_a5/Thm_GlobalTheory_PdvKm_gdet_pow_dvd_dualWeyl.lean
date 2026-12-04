-- Prove2me | Theorems.hex_6a.hex_a5.Thm_GlobalTheory_PdvKm_gdet_pow_dvd_dualWeyl
-- name    : GlobalTheory.PdvKm.gdet_pow_dvd_dualWeyl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:23:54.868256+00:00
-- url     : https://prove2.me/theorems/6aa5f828-1213-5c6b-93d3-f83f1f9efd9b
-- title:
--   Pdv Km: gdet pow dvd dual Weyl
-- statement:
--   The Pdv Km construction uses the gdet pow dvd dual Weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L588-L607
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L588-L607

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
open MvPolynomial
variable {K : Type} [Field K]

theorem GlobalTheory.PdvKm.gdet_pow_dvd_dualWeyl {n : ℕ} (μ : Fin n → ℕ) (k : ℕ) (hk : ∀ r, k ≤ μ r) :
    ∀ F ∈ Formalism.GradedWeylDivisibility.dualWeyl K n n μ, gdet K n ^ k ∣ F := by sorry
