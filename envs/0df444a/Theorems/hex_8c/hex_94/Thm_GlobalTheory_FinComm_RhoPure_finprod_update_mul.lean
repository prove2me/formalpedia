-- Prove2me | Theorems.hex_8c.hex_94.Thm_GlobalTheory_FinComm_RhoPure_finprod_update_mul
-- name    : GlobalTheory.FinComm.RhoPure.finprod_update_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:34:54.184235+00:00
-- url     : https://prove2.me/theorems/8c949e1c-0853-5cd4-9948-afe3eba86a52
-- title:
--   Rho Pure: finprod update mul
-- statement:
--   The Rho Pure construction uses the finprod update mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepPureTensorLocal.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepPureTensorLocal.lean#L50-L59

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_f5.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepPureTensorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FinComm GlobalTheory.FinComm.RhoPure
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.FinComm.RhoPure.finprod_update_mul {ι : Type} (g : ι → ℂ) (hg : (Function.mulSupport g).Finite) (v : ι) (c : ℂ) :
    ∏ᶠ u, Function.update g v (c * g v) u = c * ∏ᶠ u, g u := by sorry
