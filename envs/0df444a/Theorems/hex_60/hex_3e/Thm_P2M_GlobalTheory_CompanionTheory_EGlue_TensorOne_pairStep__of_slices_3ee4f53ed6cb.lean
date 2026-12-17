-- Prove2me | Theorems.hex_60.hex_3e.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_pairStep__of_slices_3ee4f53ed6cb
-- name    : P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_pairStep__of_slices_3ee4f53ed6cb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:08:51.725071+00:00
-- url     : https://prove2.me/theorems/603e07f7-f353-5011-bd17-ec6ff6b657b1
-- title:
--   P2 M Global Theory Companion Theory EGlue Tensor One pair Step  of slices 3ee4f53ed6cb: P2 M Global Theory Companion Theory EGlue Tensor One pair Step  of slices 3ee4f53ed6cb
-- statement:
--   The P2 M Global Theory Companion Theory EGlue Tensor One pair Step  of slices 3ee4f53ed6cb construction uses the P2 M Global Theory Companion Theory EGlue Tensor One pair Step  of slices 3ee4f53ed6cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFirstStep.lean#L194-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFirstStep.lean#L194-L224

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_c2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpan
import Definitions.hex_4d.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairFirstStep
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.TensorOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_pairStep__of_slices_3ee4f53ed6cb : PairSlices → PairStep₁ := by sorry

alias «GlobalTheory».«CompanionTheory».«EGlue».«TensorOne».«pairStep₁_of_slices» := P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_pairStep__of_slices_3ee4f53ed6cb
