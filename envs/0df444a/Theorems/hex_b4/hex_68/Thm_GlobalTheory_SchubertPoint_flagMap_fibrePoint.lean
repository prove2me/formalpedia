-- Prove2me | Theorems.hex_b4.hex_68.Thm_GlobalTheory_SchubertPoint_flagMap_fibrePoint
-- name    : GlobalTheory.SchubertPoint.flagMap_fibrePoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:25:00.850672+00:00
-- url     : https://prove2.me/theorems/b46898f8-61f3-5130-96f1-f4c4a04dbfd3
-- title:
--   Schubert Point: flag Map fibre Point
-- statement:
--   The Schubert Point construction uses the flag Map fibre Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagMapChernRootsPointPoly.lean#L156-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagMapChernRootsPointPoly.lean#L156-L182

import Mathlib
import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_14.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagMapChernRootsPointPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
open GlobalTheory GlobalTheory.SchubertPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.SchubertPoint.flagMap_fibrePoint {H : Host E} (Dw : Datum H) :
    GlobalTheory.Schubert.flagMap Dw (GlobalTheory.GoodMetric.fibrePoint Dw.mult) =
      (∏ τ : GlobalTheory.AllWt.Psi H, ∏ i : Fin Dw.p, (-X (τ, Fin.castAdd Dw.q i)) ^ (Dw.p - 1 - (i : ℕ))) *
        ∏ τ : GlobalTheory.AllWt.Psi H, ∏ j : Fin Dw.q, X (τ, Fin.natAdd Dw.p j) ^ (j : ℕ) := by sorry
