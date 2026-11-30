-- Prove2me | Theorems.hex_d2.hex_9c.Thm_GlobalTheory_LvT_ValEq_blk_round_mul
-- name    : GlobalTheory.LvT.ValEq.blk_round_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:42:34.264011+00:00
-- url     : https://prove2.me/theorems/d29cf1eb-dc9f-5028-bbcc-93960b9bb76b
-- title:
--   Val Eq: blk round mul
-- statement:
--   The Val Eq construction uses the blk round mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L198-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L198-L208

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

theorem GlobalTheory.LvT.ValEq.blk_round_mul {ι : Type} [Fintype ι] {n : ℕ} (l : ι → DomWeight n) (g k : ι → GL (Fin n) ℂ)
    (z : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    blk (fun τ => roundAct ℂ n (l τ) (g τ * k τ)) z =
      blk (fun τ => roundAct ℂ n (l τ) (g τ)) (blk (fun τ => roundAct ℂ n (l τ) (k τ)) z) := by sorry
