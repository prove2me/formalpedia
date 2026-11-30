-- Prove2me | Theorems.hex_ae.hex_80.Thm_GlobalTheory_CompanionTheory_LeibPhi_dpowM_hgp
-- name    : GlobalTheory.CompanionTheory.LeibPhi.dpowM_hgp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:35:03.135854+00:00
-- url     : https://prove2.me/theorems/ae801b35-24c9-59d6-b17f-a3db12370c33
-- title:
--   Leib Phi: dpow M hgp
-- statement:
--   The Leib Phi construction uses the dpow M hgp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusParabolicProjFactor.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusParabolicProjFactor.lean#L61-L71

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_af.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusParabolicProjFactor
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi

theorem GlobalTheory.CompanionTheory.LeibPhi.dpowM_hgp : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m j : ℕ) (s : ℝ) (h : MirabolicParabolic k m j),
    dpowM (m + j) s (h : Mir k (m + j)) = dpow m s (gpProj k m j h).1 * dpowM j s (gpProj k m j h).2 := by sorry
