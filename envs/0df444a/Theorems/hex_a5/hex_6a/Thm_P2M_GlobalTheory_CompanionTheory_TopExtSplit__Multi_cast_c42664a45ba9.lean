-- Prove2me | Theorems.hex_a5.hex_6a.Thm_P2M_GlobalTheory_CompanionTheory_TopExtSplit__Multi_cast_c42664a45ba9
-- name    : P2M_GlobalTheory_CompanionTheory_TopExtSplit__Multi_cast_c42664a45ba9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:26:03.5582+00:00
-- url     : https://prove2.me/theorems/a56ab269-ef1c-52a6-95b0-8d02254929bc
-- title:
--   P2 M Global Theory Companion Theory Top Ext Split  Multi cast c42664a45ba9: P2 M Global Theory Companion Theory Top Ext Split  Multi cast c42664a45ba9
-- statement:
--   The P2 M Global Theory Companion Theory Top Ext Split  Multi cast c42664a45ba9 construction uses the P2 M Global Theory Companion Theory Top Ext Split  Multi cast c42664a45ba9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExteriorPowerSplit.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExteriorPowerSplit.lean#L178-L181

import Mathlib
import Definitions.hex_e6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsDetEquivOfSubsingleton
import Definitions.hex_a6.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExteriorPowerSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TopExtSplit
open GlobalTheory.TopExt
variable {R F H L : Type*} [CommRing R] [AddCommGroup F] [Module R F] [AddCommGroup H] [Module R H]
  [AddCommGroup L] [Module R L]

theorem P2M_GlobalTheory_CompanionTheory_TopExtSplit__Multi_cast_c42664a45ba9 {m n : ℕ} (h : n = m) (v : Fin m → H) :
    ExteriorAlgebra.ιMulti R m v = ExteriorAlgebra.ιMulti R n (v ∘ Fin.cast h) := by sorry

alias «GlobalTheory».«CompanionTheory».«TopExtSplit».«ιMulti_cast» := P2M_GlobalTheory_CompanionTheory_TopExtSplit__Multi_cast_c42664a45ba9
