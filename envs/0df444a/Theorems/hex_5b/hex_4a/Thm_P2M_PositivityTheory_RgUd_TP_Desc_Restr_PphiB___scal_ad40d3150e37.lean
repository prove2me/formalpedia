-- Prove2me | Theorems.hex_5b.hex_4a.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___scal_ad40d3150e37
-- name    : P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___scal_ad40d3150e37
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:00:19.467235+00:00
-- url     : https://prove2.me/theorems/5b4a5f7b-8c49-5d75-b479-a9c6e37ff44c
-- title:
--   P2 M Positivity Theory Rg Ud TP Desc Restr Pphi B   scal ad40d3150e37: P2 M Positivity Theory Rg Ud TP Desc Restr Pphi B   scal ad40d3150e37
-- statement:
--   The P2 M Positivity Theory Rg Ud TP Desc Restr Pphi B   scal ad40d3150e37 construction uses the P2 M Positivity Theory Rg Ud TP Desc Restr Pphi B   scal ad40d3150e37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/ContinuousEF.lean#L95-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/ContinuousEF.lean#L95-L100

import Definitions.hex_c2.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_FbExists
import Definitions.hex_4a.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_ContinuousEF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiB
open PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p c d : ℕ} [Fact p.Prime] [CharP k p] (B : FB k (p ^ c) d) {n : ℕ}
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___scal_ad40d3150e37 (a : k) : φ B (algebraMap k (Matrix (Fin n) (Fin n) k) (a ^ p ^ c)) = algebraMap k _ a := by sorry

alias «PositivityTheory».«RgUd».«TP».«Desc».«Restr».«PphiB».«φ_scal» := P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___scal_ad40d3150e37
