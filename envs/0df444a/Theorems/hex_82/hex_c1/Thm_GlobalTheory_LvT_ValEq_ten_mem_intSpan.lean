-- Prove2me | Theorems.hex_82.hex_c1.Thm_GlobalTheory_LvT_ValEq_ten_mem_intSpan
-- name    : GlobalTheory.LvT.ValEq.ten_mem_intSpan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:42:27.176028+00:00
-- url     : https://prove2.me/theorems/82c18344-a839-52ac-af06-801a707e5cdd
-- title:
--   Val Eq: ten mem int Span
-- statement:
--   The Val Eq construction uses the ten mem int Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L226-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L226-L241

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.ValEq
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
open Formalism.UG.P
variable {D : D7}

theorem GlobalTheory.LvT.ValEq.ten_mem_intSpan {n : ℕ} (w : D.what₂.places.Pl) (lam : D.what₂.Tau → DomWeight n)
    (f : D.what₂.Tau → MvPolynomial (Fin n × Fin n) (Ow D w)) (hf : ∀ τ, f τ ∈ delSq (Ow D w) n (lam τ)) :
    ten (fun τ => MvPolynomial.map (embO D w) (f τ)) ∈ IntSpan D w lam := by sorry
