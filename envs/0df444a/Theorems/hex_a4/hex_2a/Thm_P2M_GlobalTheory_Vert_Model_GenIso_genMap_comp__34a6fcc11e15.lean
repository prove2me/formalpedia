-- Prove2me | Theorems.hex_a4.hex_2a.Thm_P2M_GlobalTheory_Vert_Model_GenIso_genMap_comp__34a6fcc11e15
-- name    : P2M_GlobalTheory_Vert_Model_GenIso_genMap_comp__34a6fcc11e15
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:11:55.781866+00:00
-- url     : https://prove2.me/theorems/a42aff77-b5a7-5dc5-9475-fd2aa243c1e9
-- title:
--   P2 M Global Theory Vert Model Gen Iso gen Map comp  34a6fcc11e15: P2 M Global Theory Vert Model Gen Iso gen Map comp  34a6fcc11e15
-- statement:
--   The P2 M Global Theory Vert Model Gen Iso gen Map comp  34a6fcc11e15 construction uses the P2 M Global Theory Vert Model Gen Iso gen Map comp  34a6fcc11e15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairPullbackComposition.lean#L126-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairPullbackComposition.lean#L126-L132

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_e7.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullbackComposition
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.VB (IsVB IsSubbundle)
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
open GlobalTheory.Vert.Model.GenIso

theorem P2M_GlobalTheory_Vert_Model_GenIso_genMap_comp__34a6fcc11e15 {Z Z₁ Z₂ : Model O} {f : Z₁.X ⟶ Z.X} {g : Z₂.X ⟶ Z₁.X}
    (hf : f ≫ Z.str = Z₁.str) (hg : g ≫ Z₁.str = Z₂.str) (hfg : (g ≫ f) ≫ Z.str = Z₂.str) :
    genMap hfg = genMap hg ≫ genMap hf := by sorry

alias «GlobalTheory».«Vert».«Model».«GenIso».«genMap_comp'» := P2M_GlobalTheory_Vert_Model_GenIso_genMap_comp__34a6fcc11e15
