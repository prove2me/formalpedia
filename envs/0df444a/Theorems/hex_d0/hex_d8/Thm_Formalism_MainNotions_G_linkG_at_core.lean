-- Prove2me | Theorems.hex_d0.hex_d8.Thm_Formalism_MainNotions_G_linkG_at_core
-- name    : Formalism.MainNotions.G.linkG_at_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:58:44.390201+00:00
-- url     : https://prove2.me/theorems/d0d8a89e-ef90-526f-91d8-d0c037ffb3bc
-- title:
--   G: link G at core
-- statement:
--   The G construction uses the link G at core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCountTheoremWithConstants.lean#L718-L809
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCountTheoremWithConstants.lean#L718-L809

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_8a.hex_4f.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
import Definitions.hex_49.hex_5e.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SplitLow
import Definitions.hex_a4.hex_eb.Def_Lemmata_GeneralBFactUpperBis_Imports
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Theorems.hex_aa.hex_d8.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_Conclusion2
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.G.linkG_at_core (X : Inst D L) (Y : LatInst D) (K : Consts) (hK : K.Nonneg) (C bo : ℝ) (hT : GatTies D)
    (hfill : ∀ w, ParametersFill X K w)
    (hlat0 : ∀ w (u : D.what₂.Word), VV X K (aL L) (bL L) (D.what₂.places.resChar w) = ∅ →
      D.what₂.places.resChar w ≠ (D.mem u).A.T → L.lenMN u w = 0)
    (hlen : LenServed X Y K)
    (hsupp : ∀ w, ((D.what₂.places.resChar w : ℕ) : ℝ) ≤ L.sc.X'' D.R.n → w ∈ L.supp)
    (hTied : LatTied hT X Y) (hNu : DV.NuDef D L)
    (h1 : AuxBlock8.Conclusion1 D L X K C bo) (h2 : AuxBlock8.Conclusion2 D L X K) (h0 : AuxBlock8.Conclusion0 D L X) (hG1 : AuxBlock8.admG1 D L X Y K)
    (hServed : ServedGIdx X K) (hSv : SvBound X K) (hIncl : NuServed X K) :
    LinkG_at X K (4 * |C| + 1) bo := by sorry
