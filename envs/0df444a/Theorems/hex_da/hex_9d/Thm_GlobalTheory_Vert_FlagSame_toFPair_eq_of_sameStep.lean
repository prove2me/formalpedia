-- Prove2me | Theorems.hex_da.hex_9d.Thm_GlobalTheory_Vert_FlagSame_toFPair_eq_of_sameStep
-- name    : GlobalTheory.Vert.FlagSame.toFPair_eq_of_sameStep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:33:41.065543+00:00
-- url     : https://prove2.me/theorems/da9d9945-ee34-5ad8-8268-3e7568726c34
-- title:
--   Flag Same: to FPair eq of same Step
-- statement:
--   The Flag Same construction uses the to FPair eq of same Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairSameStepsPointEq.lean#L104-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairSameStepsPointEq.lean#L104-L115

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_46.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullback
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairSameStepsPointEq
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.VB (IsVB)
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option linter.overlappingInstances false

theorem GlobalTheory.Vert.FlagSame.toFPair_eq_of_sameStep : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O) (E E' : B.X.Modules) (φ : B.GenIso E E') (r : ℕ) (P P' : GlobalTheory.Vert.Model.FlagPair φ r) (i : Fin r), P.fl.SameStep P'.fl i.castSucc → P.fl.SameStep P'.fl i.succ → P.fl'.SameStep P'.fl' i.castSucc → P.fl'.SameStep P'.fl' i.succ → (P.toFPair p).x i = (P'.toFPair p).x i ∧ (P.toFPair p).x' i = (P'.toFPair p).x' i ∧ (P.toFPair p).Dv i = (P'.toFPair p).Dv i := by sorry
