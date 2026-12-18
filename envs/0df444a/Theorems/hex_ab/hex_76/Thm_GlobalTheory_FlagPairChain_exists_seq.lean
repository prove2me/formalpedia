-- Prove2me | Theorems.hex_ab.hex_76.Thm_GlobalTheory_FlagPairChain_exists_seq
-- name    : GlobalTheory.FlagPairChain.exists_seq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:49:49.647815+00:00
-- url     : https://prove2.me/theorems/ab762385-14ca-5566-b764-d56cd92ab410
-- title:
--   Flag Pair Chain: exists seq
-- statement:
--   The Flag Pair Chain construction uses the exists seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairsConnectedNormalModel.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairsConnectedNormalModel.lean#L23-L30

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
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_d4.hex_ef.Thm_GlobalTheory_FlagChain_exists_seq
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.FlagPairChain.exists_seq {α : Type*} {R : α → α → Prop} {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ (m : ℕ) (g : Fin (m + 1) → α), g 0 = a ∧ g (Fin.last m) = b ∧
      ∀ j : Fin m, R (g j.castSucc) (g j.succ) := by sorry
