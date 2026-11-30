-- Prove2me | Theorems.hex_c1.hex_e8.Thm_GlobalTheory_DualSwap_mt_dualG_inv
-- name    : GlobalTheory.DualSwap.mt_dualG_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:26:11.056376+00:00
-- url     : https://prove2.me/theorems/c1e869e5-89ca-44fd-9b90-43be4bfbd3e4
-- title:
--   Dual Swap: mt dual G inv
-- statement:
--   The Dual Swap construction uses the mt dual G inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualGOfGQ.lean#L229-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualGOfGQ.lean#L229-L230

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DualSwap
variable {D : D7}
variable (S : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (hΛ : IsSelfDualC S Λ)

theorem GlobalTheory.DualSwap.mt_dualG_inv (g : GA D (dualSp S Λ hΛ)) :
    Formalism.L2.Theta.mt S (dualG S Λ hΛ g)⁻¹ = (Formalism.L2.Theta.mt (dualSp S Λ hΛ) g)ᵀ := by sorry
