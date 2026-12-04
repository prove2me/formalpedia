-- Prove2me | Theorems.hex_a4.hex_18.Thm_P2M_GlobalTheory_SymBridge_toLoc_eq_map_toMatrix__fa892d7b8167
-- name    : P2M_GlobalTheory_SymBridge_toLoc_eq_map_toMatrix__fa892d7b8167
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:41:02.487089+00:00
-- url     : https://prove2.me/theorems/a418e037-08af-5088-a7ba-a36e8e234cc8
-- title:
--   P2 M Global Theory Sym Bridge to Loc eq map to Matrix  fa892d7b8167: P2 M Global Theory Sym Bridge to Loc eq map to Matrix  fa892d7b8167
-- statement:
--   The P2 M Global Theory Sym Bridge to Loc eq map to Matrix  fa892d7b8167 construction uses the P2 M Global Theory Sym Bridge to Loc eq map to Matrix  fa892d7b8167 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ToLocEqMapToMatrix.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ToLocEqMapToMatrix.lean#L8-L12

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_5e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FreeN
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
open GlobalTheory GlobalTheory.SymBridge

theorem P2M_GlobalTheory_SymBridge_toLoc_eq_map_toMatrix__fa892d7b8167 {E k : Type} [Field E] [Field k] (ι : E →+* k) {A : Type} [Fintype A] [DecidableEq A]
    {N : ℕ} (e : A ≃ Fin N) (x : Sp E N →ₗ[E] Sp E N) :
    toLoc ι e e x = ((LinearMap.toMatrix' x).submatrix e e).map ι := by sorry

alias «GlobalTheory».«SymBridge».«toLoc_eq_map_toMatrix'» := P2M_GlobalTheory_SymBridge_toLoc_eq_map_toMatrix__fa892d7b8167
