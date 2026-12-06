-- Prove2me | Theorems.hex_b5.hex_ff.Thm_P2M_PositivityTheory_Rg_BcB_F_RS_pairSlice__e90e58608a13
-- name    : P2M_PositivityTheory_Rg_BcB_F_RS_pairSlice__e90e58608a13
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:24:54.39464+00:00
-- url     : https://prove2.me/theorems/b5ff1f10-b51a-50b5-8a13-1a0318cc3ffc
-- title:
--   P2 M Positivity Theory Rg Bc B F RS pair Slice  e90e58608a13: P2 M Positivity Theory Rg Bc B F RS pair Slice  e90e58608a13
-- statement:
--   The P2 M Positivity Theory Rg Bc B F RS pair Slice  e90e58608a13 construction uses the P2 M Positivity Theory Rg Bc B F RS pair Slice  e90e58608a13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/PPairSat.lean#L73-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/PPairSat.lean#L73-L86

import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_d5.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_PPairSat
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_F_RS_pairSlice__e90e58608a13 {U₁ : Submodule ℂ (Sm E a)} {U₂ : Submodule ℂ (Sm E b)} {G : H E a b → ℂ}
    (hG : G ∈ pairSpace U₁ U₂) (y : GA E b) : ∃ φ ∈ U₁, ∀ x, φ.1 x = G (x, y) := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«RS».«pairSlice₁» := P2M_PositivityTheory_Rg_BcB_F_RS_pairSlice__e90e58608a13
