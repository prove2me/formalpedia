-- Prove2me | Theorems.hex_4f.hex_ba.Thm_GlobalTheory_FlagPairChain_ck_pairPull
-- name    : GlobalTheory.FlagPairChain.ck_pairPull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:55:06.83737+00:00
-- url     : https://prove2.me/theorems/4fbaff62-918f-5189-8488-b198d0544e30
-- title:
--   Flag Pair Chain: ck pair Pull
-- statement:
--   The Flag Pair Chain construction uses the ck pair Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairsConnectedNormalModel.lean#L32-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairsConnectedNormalModel.lean#L32-L55

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowup
import Definitions.hex_20.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullbackStatement
import Definitions.hex_e1.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairConnectedNormalStatement
import Definitions.hex_b6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernRootFlagPullbackStatement
import Definitions.hex_3d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullDivisorClassStatement
import Definitions.hex_ef.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairsConnectedNormalModel
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_75.hex_4e.Thm_GlobalTheory_ZM_Amp_comp_str
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck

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
open GlobalTheory GlobalTheory.FlagPairChain
open GlobalTheory.Vert GlobalTheory.Vert.Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.FlagPairChain.ck_pairPull (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]
    {B B' : Model O} (f : Hom B' B)
    (hproj : ∀ (d : B.VDivQ) (Q : PicSym B.X), B'.capDeg_vp p (vPullQ f.comp_str d)
      (picSymPull f.f Q) = f.fibreDeg 1 * B.capDeg_vp p d Q)
    {E E' : B.X.Modules} {φ : B.GenIso E E'} {r : ℕ} (P : FlagPair φ r) (k : ℕ)
    (Q : PicSym B.X) :
    ck ((GlobalTheory.FlagPairExists.pairPull f.comp_str P).toFPair p) k (picSymPull f.f Q) =
      f.fibreDeg 1 * ck (P.toFPair p) k Q := by sorry
