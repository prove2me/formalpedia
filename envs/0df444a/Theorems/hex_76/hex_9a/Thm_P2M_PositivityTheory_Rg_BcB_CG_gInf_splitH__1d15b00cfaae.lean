-- Prove2me | Theorems.hex_76.hex_9a.Thm_P2M_PositivityTheory_Rg_BcB_CG_gInf_splitH__1d15b00cfaae
-- name    : P2M_PositivityTheory_Rg_BcB_CG_gInf_splitH__1d15b00cfaae
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:40:48.129553+00:00
-- url     : https://prove2.me/theorems/769afce0-1225-5616-b9b4-b0f1a5dc9e69
-- title:
--   P2 M Positivity Theory Rg Bc B CG g Inf split H  1d15b00cfaae: P2 M Positivity Theory Rg Bc B CG g Inf split H  1d15b00cfaae
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG g Inf split H  1d15b00cfaae construction uses the P2 M Positivity Theory Rg Bc B CG g Inf split H  1d15b00cfaae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PSplit.lean#L117-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PSplit.lean#L117-L118

import Definitions.hex_ee.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntZero
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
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
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E
open PositivityTheory.RgTw (G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_CG_gInf_splitH__1d15b00cfaae {a b : ℕ} (z : (InfinitePlace E → G a) × ((InfinitePlace E → G b) × Hf E a b)) (v : InfinitePlace E) :
    gInf v (splitH a b z).1 = z.1 v := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«gInf_splitH₁» := P2M_PositivityTheory_Rg_BcB_CG_gInf_splitH__1d15b00cfaae
