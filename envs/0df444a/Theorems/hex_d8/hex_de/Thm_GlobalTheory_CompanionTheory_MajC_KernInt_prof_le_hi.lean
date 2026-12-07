-- Prove2me | Theorems.hex_d8.hex_de.Thm_GlobalTheory_CompanionTheory_MajC_KernInt_prof_le_hi
-- name    : GlobalTheory.CompanionTheory.MajC.KernInt.prof_le_hi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:13.209135+00:00
-- url     : https://prove2.me/theorems/d8de8e34-eea2-54b2-acd8-23035fcc23d4
-- title:
--   Kern Int: prof le hi
-- statement:
--   The Kern Int construction uses the prof le hi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBound.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBound.lean#L59-L67

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.KernInt

theorem GlobalTheory.CompanionTheory.MajC.KernInt.prof_le_hi {s T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    prof s T r ≤ r ^ (-s - 1) * T ^ s := by sorry
