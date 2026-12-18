-- Prove2me | Theorems.hex_5a.hex_4b.Thm_P2M_GlobalTheory_Vert_Model_FlagPair_extend_fl__dd54a51eb82b
-- name    : P2M_GlobalTheory_Vert_Model_FlagPair_extend_fl__dd54a51eb82b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:12:30.694486+00:00
-- url     : https://prove2.me/theorems/5a4b5ee3-3caa-5704-aa0c-6f9fcc4d9248
-- title:
--   P2 M Global Theory Vert Model Flag Pair extend fl  dd54a51eb82b: P2 M Global Theory Vert Model Flag Pair extend fl  dd54a51eb82b
-- statement:
--   The P2 M Global Theory Vert Model Flag Pair extend fl  dd54a51eb82b construction uses the P2 M Global Theory Vert Model Flag Pair extend fl  dd54a51eb82b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubbundleGenericIsoCompatible.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubbundleGenericIsoCompatible.lean#L91-L94

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_b5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairExtendsByOne
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleGenericIsoCompatible
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_44.hex_4c.Thm_GlobalTheory_SS_StalkDer_extend
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_3b.hex_3b.Thm_ReciprocityTheory_L2DbarEstimates_F_extend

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
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.Vert.Model.FlagPair
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : GlobalTheory.Vert.Model O}
  {E E' K K' : Z.X.Modules} {r : ℕ}

theorem P2M_GlobalTheory_Vert_Model_FlagPair_extend_fl__dd54a51eb82b {φ : Z.GenIso E E'} {i : K ⟶ E} {i' : K' ⟶ E'} {ψ : Z.GenIso K K'}
    (hi : IsSubbundle i) (hi' : IsSubbundle i') (hE : IsVB E (r + 1)) (hE' : IsVB E' (r + 1))
    (hcomm : ψ.hom ≫ Z.genRes.map i' = Z.genRes.map i ≫ φ.hom) (P : FlagPair ψ r) :
    (extend hi hi' hE hE' hcomm P).fl' = P.fl'.extend i' hi' hE' := by sorry

alias «GlobalTheory».«Vert».«Model».«FlagPair».«extend_fl'» := P2M_GlobalTheory_Vert_Model_FlagPair_extend_fl__dd54a51eb82b
