-- Prove2me | Theorems.hex_a1.hex_f8.Thm_GlobalTheory_BdryUnit_ReadDet_val_eq
-- name    : GlobalTheory.BdryUnit.ReadDet.val_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:19:50.751162+00:00
-- url     : https://prove2.me/theorems/a1f8f02f-c13b-5492-a902-3d238ec731dd
-- title:
--   Read Det: val eq
-- statement:
--   The Read Det construction uses the val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatWeightRuleReadsNonvanishingDetSection.lean#L181-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatWeightRuleReadsNonvanishingDetSection.lean#L181-L192

import Mathlib
import Definitions.hex_34.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsZero
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_17.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeterminantSectionRule
import Definitions.hex_ac.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactificationOpenOfClosed
import Definitions.hex_1a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FlatSectionAndDegree
import Definitions.hex_a5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramePointCombinationMatrix
import Definitions.hex_7a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatWeightRuleReadsNonvanishingDetSection
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_a9.hex_d5.Thm_GlobalTheory_FormalValue_HasCoords_val_eq
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_27.hex_82.Thm_GlobalTheory_OneBasis_ShortSum_val_eq
import Theorems.hex_bd.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_val_eq
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_SS_Translates_val_eq
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatRow GlobalTheory.DetExtendZero GlobalTheory.ShFam GlobalTheory.LieMet GlobalTheory.FramePairGram GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.BdryUnit GlobalTheory.BdryUnit.ReadDet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)}
variable {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]
variable {V : (Xo.XF c).Opens} {τ : Psi H}
variable {sig : FramedFlatCoordinates.Rule Y V τ.1} (hU : IsOpen (FramedFlatCoordinates.compactification Y V))
  (hs : sig ∈ FramedFlatCoordinates.sections Y V τ.1)
include hU hs

theorem GlobalTheory.BdryUnit.ReadDet.val_eq {y : FrPt Xo c S} {a : FramedFlatCoordinates.Framed Y V τ.1 S (algebraMap c.F S)} (h : Matches Y V τ y a) :
    val sig y = sig S _ a := by sorry
