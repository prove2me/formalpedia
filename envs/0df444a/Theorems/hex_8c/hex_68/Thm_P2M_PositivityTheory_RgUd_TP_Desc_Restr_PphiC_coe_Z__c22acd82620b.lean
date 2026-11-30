-- Prove2me | Theorems.hex_8c.hex_68.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_coe_Z__c22acd82620b
-- name    : P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_coe_Z__c22acd82620b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:48:39.918525+00:00
-- url     : https://prove2.me/theorems/8c68737f-be10-596d-ac37-c76f98a5596b
-- title:
--   P2 M Positivity Theory Rg Ud TP Desc Restr Pphi C coe Z  c22acd82620b: P2 M Positivity Theory Rg Ud TP Desc Restr Pphi C coe Z  c22acd82620b
-- statement:
--   The P2 M Positivity Theory Rg Ud TP Desc Restr Pphi C coe Z  c22acd82620b construction uses the P2 M Positivity Theory Rg Ud TP Desc Restr Pphi C coe Z  c22acd82620b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/PowCardEqZero.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/PowCardEqZero.lean#L20-L22

import Definitions.hex_4a.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_ContinuousEF
import Definitions.hex_ab.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PowCardEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiC
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiA
  PositivityTheory.RgUd.TP.Desc.Restr.PphiB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p c d : ℕ} [Fact p.Prime] [CharP k p] (B : FB k (p ^ c) d) {n : ℕ}
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_coe_Z__c22acd82620b (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) :
    ((Z' B Z : Subalgebra k _) : Set (Matrix (Fin (n * d)) (Fin (n * d)) k)) = φ B '' (Z : Set (Matrix (Fin n) (Fin n) k)) := by sorry

alias «PositivityTheory».«RgUd».«TP».«Desc».«Restr».«PphiC».«coe_Z'» := P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_coe_Z__c22acd82620b
