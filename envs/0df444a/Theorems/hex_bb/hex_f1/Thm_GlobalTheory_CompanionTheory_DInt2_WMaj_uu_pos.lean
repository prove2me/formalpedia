-- Prove2me | Theorems.hex_bb.hex_f1.Thm_GlobalTheory_CompanionTheory_DInt2_WMaj_uu_pos
-- name    : GlobalTheory.CompanionTheory.DInt2.WMaj.uu_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:50:06.441488+00:00
-- url     : https://prove2.me/theorems/bbf17a87-00f2-5624-bce7-f3831649cc8a
-- title:
--   WMaj: uu pos
-- statement:
--   The WMaj construction uses the uu pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightMajorantBound.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightMajorantBound.lean#L26-L29

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_bd.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.WMaj

theorem GlobalTheory.CompanionTheory.DInt2.WMaj.uu_pos (h : M22) (hΔ : 0 < (Matrix.of h).det) : 0 < uu h := by sorry
