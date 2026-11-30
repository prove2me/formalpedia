-- Prove2me | Theorems.hex_a3.hex_ef.Thm_GlobalTheory_AmbCrd_frm_of_posDef
-- name    : GlobalTheory.AmbCrd.frm_of_posDef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:51:30.926693+00:00
-- url     : https://prove2.me/theorems/a3efa004-d2cb-5da8-a8e1-e0f9e1a93b8a
-- title:
--   Amb Crd: frm of pos Def
-- statement:
--   The Amb Crd construction uses the frm of pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrmOfPosDef.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrmOfPosDef.lean#L28-L31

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
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.AmbCrd.frm_of_posDef {n : ℕ} (H : Matrix (Fin n) (Fin n) K) (v : InfinitePlace K) (h : (H.map v.embedding).PosDef) :
    frm H v = frameOf (H.map v.embedding) := by sorry
