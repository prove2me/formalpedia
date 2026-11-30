-- Prove2me | Theorems.hex_78.hex_e6.Thm_GlobalTheory_CompanionTheory_LeibPhi_det_hgp
-- name    : GlobalTheory.CompanionTheory.LeibPhi.det_hgp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:34:56.294952+00:00
-- url     : https://prove2.me/theorems/78e6d466-ff54-5251-b02c-f75307b0a755
-- title:
--   Leib Phi: det hgp
-- statement:
--   The Leib Phi construction uses the det hgp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusParabolicProjFactor.lean#L10-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusParabolicProjFactor.lean#L10-L59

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

theorem GlobalTheory.CompanionTheory.LeibPhi.det_hgp (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (m j : ℕ) (h : MirabolicParabolic k m j) :
    GeneralLinearGroup.det ((h : Mir k (m + j)) : GL (Fin (m + j + 1)) k) =
      GeneralLinearGroup.det (gpProj k m j h).1 *
        GeneralLinearGroup.det ((gpProj k m j h).2 : GL (Fin (j + 1)) k) := by sorry
