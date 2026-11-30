-- Prove2me | Theorems.hex_a4.hex_e5.Thm_PositivityTheory_Rg_BcB_CV_Glob1Aux_emb_conj
-- name    : PositivityTheory.Rg.BcB.CV.Glob1Aux.emb_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:08:41.800935+00:00
-- url     : https://prove2.me/theorems/a4e5739f-8ef6-589c-a2c3-4eefc55323fb
-- title:
--   Glob1 Aux: emb conj
-- statement:
--   The Glob1 Aux construction uses the emb conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/ExistsMeasure.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/ExistsMeasure.lean#L12-L14

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_0b.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_ExistsMeasure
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.Glob1Aux
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4

theorem PositivityTheory.Rg.BcB.CV.Glob1Aux.emb_conj {E : Type} [Field E] [NumberField E] [IsCMField E] (v : InfinitePlace E) (x : E) :
    v.embedding (conjE E x) = starRingEnd ℂ (v.embedding x) := by sorry
