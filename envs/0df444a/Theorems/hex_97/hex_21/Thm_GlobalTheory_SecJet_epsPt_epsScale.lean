-- Prove2me | Theorems.hex_97.hex_21.Thm_GlobalTheory_SecJet_epsPt_epsScale
-- name    : GlobalTheory.SecJet.epsPt_epsScale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:33:47.470154+00:00
-- url     : https://prove2.me/theorems/97214157-9f7e-5725-bd87-d1d907843118
-- title:
--   Sec Jet: eps Pt eps Scale
-- statement:
--   The Sec Jet construction uses the eps Pt eps Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetValueTangentCombinationSmul.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetValueTangentCombinationSmul.lean#L88-L94

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_07.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetValueTangentCombinationSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.SecJet
variable {R : Type} [CommRing R]

theorem GlobalTheory.SecJet.epsPt_epsScale {G : Over (Sp R)} [GrpObj G] (y : epsR R ⟶ G) (a : R) (k : ℕ) :
    epsPt (epsScale R a ≫ y) k = scaleO a k ≫ epsPt y k := by sorry
