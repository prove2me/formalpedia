-- Prove2me | Theorems.hex_ce.hex_43.Thm_GlobalTheory_FlagPairChain_exists_update
-- name    : GlobalTheory.FlagPairChain.exists_update
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:20:44.343278+00:00
-- url     : https://prove2.me/theorems/ce433752-4a5f-5eab-a267-6631fd16c72e
-- title:
--   Flag Pair Chain: exists update
-- statement:
--   The Flag Pair Chain construction uses the exists update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairConnectedNormal.lean#L89-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairConnectedNormal.lean#L89-L110

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowup
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_71.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsomorphismPullbackCompStatement
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoFlagPairSubbundleCompatStatement
import Definitions.hex_c4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairConnectedNormal
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_15.hex_89.Thm_GlobalTheory_FlagChain_exists_update
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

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

theorem GlobalTheory.FlagPairChain.exists_update {Z : Model O} {E E' : Z.X.Modules} {φ : Z.GenIso E E'} {r : ℕ}
    (P : FlagPair φ r) (j : Fin (r + 1)) {H H' : Z.X.Modules} {κ : H ⟶ E} {κ' : H' ⟶ E'}
    (ψ : Z.GenIso H H') (hψ : ψ.hom ≫ Z.genRes.map κ' = Z.genRes.map κ ≫ φ.hom)
    (hs : IsSubbundle κ) (hs' : IsSubbundle κ') (hv : IsVB H j) (hv' : IsVB H' j)
    (hl : j ≠ Fin.last r)
    (h₁ : ∀ i : Fin r, i.succ = j → Le (P.fl.ι i.castSucc) κ)
    (h₁' : ∀ i : Fin r, i.succ = j → Le (P.fl'.ι i.castSucc) κ')
    (h₂ : ∀ i : Fin r, i.castSucc = j → Le κ (P.fl.ι i.succ))
    (h₂' : ∀ i : Fin r, i.castSucc = j → Le κ' (P.fl'.ι i.succ)) :
    ∃ Q : FlagPair φ r, Same (Q.fl.ι j) κ ∧ Same (Q.fl'.ι j) κ' ∧
      ∀ i, i ≠ j → Same (Q.fl.ι i) (P.fl.ι i) ∧ Same (Q.fl'.ι i) (P.fl'.ι i) := by sorry
