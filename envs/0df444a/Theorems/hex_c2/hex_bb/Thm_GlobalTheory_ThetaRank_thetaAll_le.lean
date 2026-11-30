-- Prove2me | Theorems.hex_c2.hex_bb.Thm_GlobalTheory_ThetaRank_thetaAll_le
-- name    : GlobalTheory.ThetaRank.thetaAll_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:08:52.936713+00:00
-- url     : https://prove2.me/theorems/c2bb3897-bc1d-5f8c-803f-44811be55c05
-- title:
--   Theta Rank: theta All le
-- statement:
--   The Theta Rank construction uses the theta All le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L483-L489
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L483-L489

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)

theorem GlobalTheory.ThetaRank.thetaAll_le (E : ExpDat Y) (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ) (C : ClassAt Y i j b k ∅ 1)
    (hR : SeriesRational Y E i j b k C) (h1 : C.SeriesLaw) (h2 : C.LatticeLaw) :
    C.thetaAll ≤ (ThJ Y E i j b).baseChange (X.Ok i k) := by sorry
