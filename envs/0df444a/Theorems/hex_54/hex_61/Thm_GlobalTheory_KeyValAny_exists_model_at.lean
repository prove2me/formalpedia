-- Prove2me | Theorems.hex_54.hex_61.Thm_GlobalTheory_KeyValAny_exists_model_at
-- name    : GlobalTheory.KeyValAny.exists_model_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:09:25.668039+00:00
-- url     : https://prove2.me/theorems/5461ec4d-dc02-5041-aa39-e479d09cee05
-- title:
--   Key Val Any: exists model at
-- statement:
--   The Key Val Any construction uses the exists model at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeyRuleValuationNonnegIntegralFramedPoint.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeyRuleValuationNonnegIntegralFramedPoint.lean#L18-L40

import Mathlib
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Definitions.hex_db.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleIsUnitAtBadLevelPlaceStatement
import Definitions.hex_5f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleValuationNonnegIntegralFramedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyValAny
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LamT GlobalTheory.KeyFourth GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
open GlobalTheory.KeyIntegralVal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.KeyValAny.exists_model_at (Xo : Moduli Dw l) (c : Coeff l) (hpq : 1 ≤ Dw.p + Dw.q)
    (la : HeightOneSpectrum (𝓞 c.F)) {p : ℕ} (hp : p.Prime) (hpl : (p : 𝓞 c.F) ∈ la.asIdeal) (hgp : l.GoodAt p) :
    ∃ (W : ValuationSubring ℂ) (Y : Model Xo c (c.V W).subtype),
      c.V W = (la.valuation c.F).valuationSubring ∧ Y.LevelStructureConditions p ∧ Y.N3 ∧ Y.N4 ∧ Y.SplitFibres := by sorry
