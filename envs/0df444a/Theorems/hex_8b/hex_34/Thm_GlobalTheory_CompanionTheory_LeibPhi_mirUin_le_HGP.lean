-- Prove2me | Theorems.hex_8b.hex_34.Thm_GlobalTheory_CompanionTheory_LeibPhi_mirUin_le_HGP
-- name    : GlobalTheory.CompanionTheory.LeibPhi.mirUin_le_HGP
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:41:46.502166+00:00
-- url     : https://prove2.me/theorems/8b3405c0-2651-58a7-8fb5-9c985e90c23a
-- title:
--   Leib Phi: mir Uin le HGP
-- statement:
--   The Leib Phi construction uses the mir Uin le HGP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicUnipotentLeParabolic.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicUnipotentLeParabolic.lean#L14-L36

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_f7.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentLeParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi

theorem GlobalTheory.CompanionTheory.LeibPhi.mirUin_le_HGP (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (m j : ℕ) : MirUin k (m + j) ≤ MirabolicParabolic k m j := by sorry
