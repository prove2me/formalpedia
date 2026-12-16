-- Prove2me | Theorems.hex_b4.hex_f1.Thm_GlobalTheory_JSW_padNat_eq_zero_iff
-- name    : GlobalTheory.JSW.padNat_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:01:58.497835+00:00
-- url     : https://prove2.me/theorems/b4f1d52d-e3dd-58c0-b32d-f6fe45004dfc
-- title:
--   JSW: pad Nat eq zero iff
-- statement:
--   The JSW construction uses the pad Nat eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockEmbeddingGLTorusElementZeroPadded.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockEmbeddingGLTorusElementZeroPadded.lean#L48-L56

import Mathlib
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadNatZero
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_60.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockEmbeddingGLTorusElementZeroPadded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW
variable {R S : Type} [CommRing R] [CommRing S] {j n : ℕ}

theorem GlobalTheory.JSW.padNat_eq_zero_iff {m n : ℕ} (hmn : m ≤ n) (v : Fin m → ℕ) :
    GlobalTheory.RSnmUnf.padNat (n := n) v = 0 ↔ v = 0 := by sorry
