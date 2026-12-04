-- Prove2me | Theorems.hex_cf.hex_9b.Thm_P2M_GlobalTheory_ChainOnto_FrameAct_conj_inv_val__265e61028d08
-- name    : P2M_GlobalTheory_ChainOnto_FrameAct_conj_inv_val__265e61028d08
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:37:13.972363+00:00
-- url     : https://prove2.me/theorems/cf9bb0a2-66a3-56c8-bbf6-f7b7f853d205
-- title:
--   P2 M Global Theory Chain Onto Frame Act conj inv val  265e61028d08: P2 M Global Theory Chain Onto Frame Act conj inv val  265e61028d08
-- statement:
--   The P2 M Global Theory Chain Onto Frame Act conj inv val  265e61028d08 construction uses the P2 M Global Theory Chain Onto Frame Act conj inv val  265e61028d08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FrameMatrixWeilPairActionLeftInv.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FrameMatrixWeilPairActionLeftInv.lean#L18-L20

import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_65.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameMatrixWeilPairActionLeftInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.FrameAct

theorem P2M_GlobalTheory_ChainOnto_FrameAct_conj_inv_val__265e61028d08 {D : D7} {n : ℕ} (β y : GL (Fin n) (Lev.EAf D)) :
    ((β⁻¹ * y * β)⁻¹ : GL (Fin n) (Lev.EAf D)).1 = (β⁻¹).1 * (y⁻¹).1 * β.1 := by sorry

alias «GlobalTheory».«ChainOnto».«FrameAct».«conj_inv_val'» := P2M_GlobalTheory_ChainOnto_FrameAct_conj_inv_val__265e61028d08
