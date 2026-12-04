-- Prove2me | Theorems.hex_6e.hex_2a.Thm_GlobalTheory_PdvKm_prod_zpow_split
-- name    : GlobalTheory.PdvKm.prod_zpow_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:16:28.727777+00:00
-- url     : https://prove2.me/theorems/6e2a4d83-2fb3-545c-a5f6-8dedd00ee263
-- title:
--   Pdv Km: prod zpow split
-- statement:
--   The Pdv Km construction uses the prod zpow split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L430-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L430-L434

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

theorem GlobalTheory.PdvKm.prod_zpow_split {ι : Type} [Fintype ι] (d : ι → ℂ) (hd : ∀ τ, d τ ≠ 0) (s : ι → ℤ) (k : ι → ℕ) :
    ∏ τ, d τ ^ ((k τ : ℤ) - s τ) = (∏ τ, d τ ^ (-(s τ))) * ∏ τ, d τ ^ k τ := by sorry
