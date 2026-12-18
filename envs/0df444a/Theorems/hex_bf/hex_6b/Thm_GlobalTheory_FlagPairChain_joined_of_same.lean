-- Prove2me | Theorems.hex_bf.hex_6b.Thm_GlobalTheory_FlagPairChain_joined_of_same
-- name    : GlobalTheory.FlagPairChain.joined_of_same
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:13:17.60286+00:00
-- url     : https://prove2.me/theorems/bf6bd8a8-6e74-504b-b56a-a158d800dcff
-- title:
--   Flag Pair Chain: joined of same
-- statement:
--   The Flag Pair Chain construction uses the joined of same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairConnectedNormal.lean#L186-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairConnectedNormal.lean#L186-L214

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowup
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_71.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsomorphismPullbackCompStatement
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoFlagPairSubbundleCompatStatement
import Definitions.hex_c4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairConnectedNormal
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_80.hex_c7.Thm_GlobalTheory_FlagChain_joined_of_same
import Theorems.hex_75.hex_4e.Thm_GlobalTheory_ZM_Amp_comp_str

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
open GlobalTheory GlobalTheory.FlagPairChain
open GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.FlagChain GlobalTheory.FlagPairExists
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.FlagPairChain.joined_of_same (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (n : ℕ) : ∀ (B : Model O), IsNormalScheme B.X → ∀ {E E' : B.X.Modules}
    {φ : B.GenIso E E'} {r : ℕ}, n ≤ r → ∀ P P' : FlagPair φ r,
    (∀ i : Fin (r + 1), n ≤ i → Same (P.fl.ι i) (P'.fl.ι i) ∧ Same (P.fl'.ι i) (P'.fl'.ι i)) →
    ∃ (B' : Model O) (f : Hom B' B), IsNormalScheme B'.X ∧ f.relDim = 0 ∧
      Joined (pairPull f.comp_str P) (pairPull f.comp_str P') := by sorry
