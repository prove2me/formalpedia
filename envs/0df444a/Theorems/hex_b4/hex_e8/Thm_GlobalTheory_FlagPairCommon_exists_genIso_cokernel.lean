-- Prove2me | Theorems.hex_b4.hex_e8.Thm_GlobalTheory_FlagPairCommon_exists_genIso_cokernel
-- name    : GlobalTheory.FlagPairCommon.exists_genIso_cokernel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T22:41:06.490872+00:00
-- url     : https://prove2.me/theorems/b4e808b8-b97e-5ba7-bc37-d75de1ceddb6
-- title:
--   Flag Pair Common: exists gen Iso cokernel
-- statement:
--   The Flag Pair Common construction uses the exists gen Iso cokernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsoFlagPairSubbundleCompat.lean#L148-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsoFlagPairSubbundleCompat.lean#L148-L153

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowup
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_e4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelNonvanishingWeights
import Definitions.hex_b2.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleMapDeterminedGeneric
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_ac.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoFlagPairSubbundleCompat
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open GlobalTheory.FlagChain (Le)
open GlobalTheory GlobalTheory.FlagPairCommon
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.FlagPairCommon.exists_genIso_cokernel {B : Model O} {H G H' G' : B.X.Modules} (u : H ⟶ G) (u' : H' ⟶ G')
    (ψ : B.GenIso H H') (γ : B.GenIso G G') (h : B.genRes.map u ≫ γ.hom = ψ.hom ≫ B.genRes.map u') :
    ∃ l : B.GenIso (cokernel u) (cokernel u'),
      γ.hom ≫ B.genRes.map (cokernel.π u') = B.genRes.map (cokernel.π u) ≫ l.hom := by sorry
