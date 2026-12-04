-- Prove2me | Theorems.hex_56.hex_9d.Thm_GlobalTheory_DetFields_iE_det
-- name    : GlobalTheory.DetFields.iE_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:45:09.706641+00:00
-- url     : https://prove2.me/theorems/569d535b-57d2-5176-8d5d-bc9e92b4e2ec
-- title:
--   Det Fields: i E det
-- statement:
--   The Det Fields construction uses the i E det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DetUnitaryStabiliserSelfDualLatticeNormOne.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DetUnitaryStabiliserSelfDualLatticeNormOne.lean#L11-L16

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_18.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntegralDetOfStable
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Definitions.hex_4b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumPeriodIdealFgAndSelfDual
import Definitions.hex_5b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryStabiliserSelfDualLatticeNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.DetFields
open GlobalTheory.Mem.Col2.JetEx.VacEqPf

theorem GlobalTheory.DetFields.iE_det {D : D7} {X : Fields} (s : Seam D X) {n : ℕ} (γ : Sp X.E n ≃ₗ[X.E] Sp X.E n) :
    s.iE ((LinearEquiv.det γ : X.Eˣ) : X.E) = (matOf s γ).det := by sorry
