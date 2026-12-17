-- Prove2me | Theorems.hex_8b.hex_42.Thm_P2M_GlobalTheory_ShFam_ConjMet_gen_eq__90fae951557d
-- name    : P2M_GlobalTheory_ShFam_ConjMet_gen_eq__90fae951557d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:28:36.205597+00:00
-- url     : https://prove2.me/theorems/8b427a6f-4225-584a-a539-cfeb8df8fd19
-- title:
--   P2 M Global Theory Sh Fam Conj Met gen eq  90fae951557d: P2 M Global Theory Sh Fam Conj Met gen eq  90fae951557d
-- statement:
--   The P2 M Global Theory Sh Fam Conj Met gen eq  90fae951557d construction uses the P2 M Global Theory Sh Fam Conj Met gen eq  90fae951557d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MetricConjugationSymmetry.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MetricConjugationSymmetry.lean#L60-L62

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ConjMet
open ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.ShFam.FlagCpt
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
variable {σ σ' : c.F →+* ℂ} {y : CxPts (genStr Z) σ} {y' : CxPts (genStr Z) σ'}

theorem P2M_GlobalTheory_ShFam_ConjMet_gen_eq__90fae951557d (e : y'.1 = spMap (starRingEnd ℂ) ≫ y.1) :
    y.1 ≫ genι Z = spMap (starRingEnd ℂ) ≫ y'.1 ≫ genι Z := by sorry

alias «GlobalTheory».«ShFam».«ConjMet».«gen_eq'» := P2M_GlobalTheory_ShFam_ConjMet_gen_eq__90fae951557d
