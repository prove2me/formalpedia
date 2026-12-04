-- Prove2me | Theorems.hex_54.hex_0e.Thm_GlobalTheory_PdvKm_VV_eq_WtPol
-- name    : GlobalTheory.PdvKm.VV_eq_WtPol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:09:03.182153+00:00
-- url     : https://prove2.me/theorems/540e2275-520e-5304-8728-f008e04c099a
-- title:
--   Pdv Km: VV eq Wt Pol
-- statement:
--   The Pdv Km construction uses the VV eq Wt Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L422-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L422-L424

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

theorem GlobalTheory.PdvKm.VV_eq_WtPol {K : Type} [Field K] [Infinite K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) :
    Formalism.L2.DIV.VV K lam = WtPol K (fun τ r => (lam τ).natW r) := by sorry
