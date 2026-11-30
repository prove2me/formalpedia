-- Prove2me | Theorems.hex_d7.hex_5d.Thm_GlobalTheory_IotaDet_exists_adapted_basis
-- name    : GlobalTheory.IotaDet.exists_adapted_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:43:02.391489+00:00
-- url     : https://prove2.me/theorems/d75d9a38-83f2-534c-ab8b-e2e7ab5cec83
-- title:
--   Iota Det: exists adapted basis
-- statement:
--   The Iota Det construction uses the exists adapted basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L37-L48

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet

theorem GlobalTheory.IotaDet.exists_adapted_basis {C V : Type} [Field C] [AddCommGroup V] [Module C V]
    [FiniteDimensional C V] (K : Submodule C V) {N : ℕ} (hN : Module.finrank C V = N) :
    ∃ x : Module.Basis (Fin N) C V, ∀ i : Fin N, (i : ℕ) < Module.finrank C K → x i ∈ K := by sorry
