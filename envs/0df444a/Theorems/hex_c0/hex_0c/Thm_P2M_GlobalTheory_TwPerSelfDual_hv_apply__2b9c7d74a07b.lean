-- Prove2me | Theorems.hex_c0.hex_0c.Thm_P2M_GlobalTheory_TwPerSelfDual_hv_apply__2b9c7d74a07b
-- name    : P2M_GlobalTheory_TwPerSelfDual_hv_apply__2b9c7d74a07b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:52:46.31438+00:00
-- url     : https://prove2.me/theorems/c00ca672-9874-519f-a8a2-f5180a4ab147
-- title:
--   P2 M Global Theory Tw Per Self Dual hv apply  2b9c7d74a07b: P2 M Global Theory Tw Per Self Dual hv apply  2b9c7d74a07b
-- statement:
--   The P2 M Global Theory Tw Per Self Dual hv apply  2b9c7d74a07b construction uses the P2 M Global Theory Tw Per Self Dual hv apply  2b9c7d74a07b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AltENsmulLeft.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AltENsmulLeft.lean#L16-L17

import Mathlib
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianCocycleIntegralOfLocalStatement
import Definitions.hex_31.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNotMemDvdLocallyAway
import Definitions.hex_d6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AltENsmulLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TwPerSelfDual
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Th1.H
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] {a b : ℕ}

theorem P2M_GlobalTheory_TwPerSelfDual_hv_apply__2b9c7d74a07b (sc : ℝ) (z w : VV ι a b) :
    HV sc z w = (sc : ℂ) * ∑ τ, ∑ i, ∑ j, z τ i j * (starRingEnd ℂ) (w τ i j) := by sorry

alias «GlobalTheory».«TwPerSelfDual».«hv_apply'» := P2M_GlobalTheory_TwPerSelfDual_hv_apply__2b9c7d74a07b
