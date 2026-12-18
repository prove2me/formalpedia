-- Prove2me | Theorems.hex_4e.hex_ee.Thm_P2M_GlobalTheory_FlagPairCommon_exists_effCartier__4dee949b4665
-- name    : P2M_GlobalTheory_FlagPairCommon_exists_effCartier__4dee949b4665
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:45:47.429526+00:00
-- url     : https://prove2.me/theorems/4eee9a07-fac9-5cb6-b873-14d0e397bfc5
-- title:
--   P2 M Global Theory Flag Pair Common exists eff Cartier  4dee949b4665: P2 M Global Theory Flag Pair Common exists eff Cartier  4dee949b4665
-- statement:
--   The P2 M Global Theory Flag Pair Common exists eff Cartier  4dee949b4665 construction uses the P2 M Global Theory Flag Pair Common exists eff Cartier  4dee949b4665 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsoFlagPairSubbundleCompat.lean#L112-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsoFlagPairSubbundleCompat.lean#L112-L127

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
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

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

theorem P2M_GlobalTheory_FlagPairCommon_exists_effCartier__4dee949b4665 [CharZero O] (B : Model O) (hn : GlobalTheory.IsNormalScheme B.X) (J J' : B.X.IdealSheafData)
    (hJ : genericPoint B.X ∉ J.support) (hJ' : genericPoint B.X ∉ J'.support) :
    ∃ (B' : Model O) (f : Model.Hom B' B), GlobalTheory.IsNormalScheme B'.X ∧ f.relDim = 0 ∧
      ReciprocityTheory.AnForm.R.FinalTheorems.EffCartier (J.comap f.f) ∧ ReciprocityTheory.AnForm.R.FinalTheorems.EffCartier (J'.comap f.f) := by sorry

alias «GlobalTheory».«FlagPairCommon».«exists_effCartier₂» := P2M_GlobalTheory_FlagPairCommon_exists_effCartier__4dee949b4665
