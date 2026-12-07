-- Prove2me | Theorems.hex_d0.hex_0b.Thm_PositivityTheory_Rg_BcB_F_Op_adjValEq
-- name    : PositivityTheory.Rg.BcB.F.Op.adjValEq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:03:22.811928+00:00
-- url     : https://prove2.me/theorems/d00b8d86-c607-5b0b-b8db-ba17d06106f6
-- title:
--   Op: adj Val Eq
-- statement:
--   The Op construction uses the adj Val Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/LogSizeInv.lean#L127-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/LogSizeInv.lean#L127-L135

import Definitions.hex_21.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GlobalTheory
import Definitions.hex_7c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_LogSizeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Op
attribute [local instance] bsG bsF
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (B : Block E)

theorem PositivityTheory.Rg.BcB.F.Op.adjValEq (h2 : MultAlg) (t : PT B) (ht : t.Ok) (χa : InfinitePlace E → Inf B.a)
    (χb : InfinitePlace E → Inf B.b) (ha : ∀ v, IsHerm (χa v)) (hb : ∀ v, IsHerm (χb v)) :
    t.adj.val χa χb = starRingEnd ℂ (t.val χa χb) := by sorry
