-- Prove2me | Theorems.hex_93.hex_de.Thm_GlobalTheory_Mem_EigenLine_half_ne_zero
-- name    : GlobalTheory.Mem.EigenLine.half_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:58:35.391529+00:00
-- url     : https://prove2.me/theorems/93deaeeb-a18d-5ad0-88a3-26cc5188e3bb
-- title:
--   Eigen Line: half ne zero
-- statement:
--   The Eigen Line construction uses the half ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemInvMulDifferent.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemInvMulDifferent.lean#L14-L22

import Mathlib
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_46.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemInvMulDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField GlobalTheory.Mem.Per
open scoped Pointwise nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.EigenLine
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.Mem.EigenLine.half_ne_zero :
    ((H.𝔟 : Ideal (𝓞 H.E)) : FractionalIdeal (𝓞 H.E)⁰ H.E) ≠ 0 := by sorry
