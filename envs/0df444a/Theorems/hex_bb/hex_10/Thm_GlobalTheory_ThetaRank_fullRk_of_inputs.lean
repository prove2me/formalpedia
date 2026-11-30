-- Prove2me | Theorems.hex_bb.hex_10.Thm_GlobalTheory_ThetaRank_fullRk_of_inputs
-- name    : GlobalTheory.ThetaRank.fullRk_of_inputs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:09:00.509672+00:00
-- url     : https://prove2.me/theorems/bb1012c8-138e-5055-914a-49ec1b6f4d4d
-- title:
--   Theta Rank: full Rk of inputs
-- statement:
--   The Theta Rank construction uses the full Rk of inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L512-L517
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L512-L517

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

theorem GlobalTheory.ThetaRank.fullRk_of_inputs (D : D7) (E : XD D) (k : ℕ) (C : ClassFam D k) (Z : CxFam D k)
    (h0 : ClassSumFormula D k C) (hR : Rationality D E k C) (h1 : PartsSum D k Z) (h2 : ThetaGramPos D k Z)
    (h3 : GoodProjector D k Z) :
    ∀ i, D.ntw.NonzeroIndexPlace i → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, FullRk D.nexp E i j b (SgJ D.nexp E i j b) := by sorry
