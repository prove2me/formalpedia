-- Prove2me | Theorems.hex_b9.hex_a2.Thm_GlobalTheory_AmbCrd_rdx_apply
-- name    : GlobalTheory.AmbCrd.rdx_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:36:43.48682+00:00
-- url     : https://prove2.me/theorems/b9a29d54-10aa-5fff-8084-05667288991c
-- title:
--   Amb Crd: rdx apply
-- statement:
--   The Amb Crd construction uses the rdx apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrmOfPosDef.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrmOfPosDef.lean#L41-L41

import Mathlib
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.AmbCrd
open Formalism.L2.DIV
variable {K : Type} [Field K]

theorem GlobalTheory.AmbCrd.rdx_apply {a b : ℕ} (h : a = b) (x : Fin b → K) (i : Fin a) : rdx h x i = x (Fin.cast h i) := by sorry
