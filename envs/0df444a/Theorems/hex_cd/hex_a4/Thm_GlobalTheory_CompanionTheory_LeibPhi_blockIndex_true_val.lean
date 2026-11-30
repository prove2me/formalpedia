-- Prove2me | Theorems.hex_cd.hex_a4.Thm_GlobalTheory_CompanionTheory_LeibPhi_blockIndex_true_val
-- name    : GlobalTheory.CompanionTheory.LeibPhi.blockIndex_true_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:22:55.458302+00:00
-- url     : https://prove2.me/theorems/cda4d5a3-2ee6-5a98-ae6f-a2f0e351c31f
-- title:
--   Leib Phi: block Index true val
-- statement:
--   The Leib Phi construction uses the block Index true val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCIndValue.lean#L150-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCIndValue.lean#L150-L151

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_92.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulInvMemQOfRowQEq
import Definitions.hex_36.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGlLastRowEq
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LeibPhi.blockIndex_true_val (m j : ℕ) (b : Fin (j + 1)) : ((eGP m j ⟨true, b⟩ : Fin (m + j + 1)) : ℕ) = m + b := by sorry
