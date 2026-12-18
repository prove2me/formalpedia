-- Prove2me | Theorems.hex_4b.hex_f4.Thm_GlobalTheory_FlagPairChain_exists_gen
-- name    : GlobalTheory.FlagPairChain.exists_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:18:05.583127+00:00
-- url     : https://prove2.me/theorems/4bf4f11c-4ab2-53a2-860a-7e26dee1faa6
-- title:
--   Flag Pair Chain: exists gen
-- statement:
--   The Flag Pair Chain construction uses the exists gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairConnectedNormal.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairConnectedNormal.lean#L78-L87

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
import Theorems.hex_2d.hex_28.Thm_GlobalTheory_CoordToExt_Refines_exists_gen
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4a.hex_16.Thm_GlobalTheory_FieldDescentGen_exists_gen
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_28.hex_0c.Thm_GlobalTheory_FrameUnif_ThetaPtEx_exists_gen
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_01.hex_42.Thm_GlobalTheory_KS_DlogPol_exists_gen
import Theorems.hex_95.hex_4d.Thm_GlobalTheory_Mem_FieldsEx_exists_gen
import Theorems.hex_57.hex_17.Thm_GlobalTheory_MulFiniteAny_exists_gen
import Theorems.hex_2b.hex_95.Thm_GlobalTheory_SW_Lev_exists_gen
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0b.hex_99.Thm_GlobalTheory_ThetaBundleSym_exists_gen
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_c7.hex_2a.Thm_GlobalTheory_WeightGen_HasGen_exists_gen
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_20.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_exists_gen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_bc.hex_66.Thm_ReciprocityTheory_PGsh_Up_U3_exists_gen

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

theorem GlobalTheory.FlagPairChain.exists_gen {Z : Model O} {E E' A A' C C' : Z.X.Modules} (φ : Z.GenIso E E')
    {a : A ⟶ E} {a' : A' ⟶ E'} {b : C ⟶ E} {b' : C' ⟶ E'} (ha : Same a b) (ha' : Same a' b')
    (ψ : Z.GenIso C C') (hψ : ψ.hom ≫ Z.genRes.map b' = Z.genRes.map b ≫ φ.hom) :
    ∃ χ : Z.GenIso A A', χ.hom ≫ Z.genRes.map a' = Z.genRes.map a ≫ φ.hom := by sorry
