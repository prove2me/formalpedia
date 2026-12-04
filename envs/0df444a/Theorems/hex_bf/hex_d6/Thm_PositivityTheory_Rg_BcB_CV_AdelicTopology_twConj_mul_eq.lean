-- Prove2me | Theorems.hex_bf.hex_d6.Thm_PositivityTheory_Rg_BcB_CV_AdelicTopology_twConj_mul_eq
-- name    : PositivityTheory.Rg.BcB.CV.AdelicTopology.twConj_mul_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:00:40.701399+00:00
-- url     : https://prove2.me/theorems/bfd63740-ac7a-57cf-bef1-4563cc86009e
-- title:
--   Adelic Topology: tw Conj mul eq
-- statement:
--   The Adelic Topology construction uses the tw Conj mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/PCutInt.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/PCutInt.lean#L12-L15

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_b5.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSdot
import Definitions.hex_05.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PCutInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.AdelicTopology
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem PositivityTheory.Rg.BcB.CV.AdelicTopology.twConj_mul_eq {G : Type} [Group G] (θ : Monoid.End G) (a b δ : G) :
    twConj θ (a * b) δ = twConj θ b (twConj θ a δ) := by sorry
