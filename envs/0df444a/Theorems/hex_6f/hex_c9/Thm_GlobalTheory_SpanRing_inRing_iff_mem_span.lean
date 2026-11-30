-- Prove2me | Theorems.hex_6f.hex_c9.Thm_GlobalTheory_SpanRing_inRing_iff_mem_span
-- name    : GlobalTheory.SpanRing.inRing_iff_mem_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:04:33.086341+00:00
-- url     : https://prove2.me/theorems/6fc93300-093a-5782-8133-9036011bc37a
-- title:
--   Span Ring: in Ring iff mem span
-- statement:
--   The Span Ring construction uses the in Ring iff mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanRingCornerIdealModuleIff.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanRingCornerIdealModuleIff.lean#L16-L28

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SpanRing
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
variable {Γ X A : Type} [Group Γ] [CommRing A] {n : ℕ}
  (T : Subalgebra A (X → A)) (rep : X → (Γ →* GL (Fin n) A))

theorem GlobalTheory.SpanRing.inRing_iff_mem_span (a : X → Matrix (Fin n) (Fin n) A) :
    InRing T rep a ↔ a ∈ Submodule.span A (gens T rep) := by sorry
