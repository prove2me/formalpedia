-- Prove2me | Theorems.hex_ad.hex_ee.Thm_GlobalTheory_ConsGeo_GenDeg_sum_interPoly
-- name    : GlobalTheory.ConsGeo.GenDeg.sum_interPoly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:30:33.293408+00:00
-- url     : https://prove2.me/theorems/adeee1c2-0fff-50a7-ba26-aaa52b1080f3
-- title:
--   Gen Deg: sum inter Poly
-- statement:
--   The Gen Deg construction uses the sum inter Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/GeoAll.lean#L232-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/GeoAll.lean#L232-L260

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportional
import Definitions.hex_ae.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousMemSpanLinearRoots
import Definitions.hex_87.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimComponent
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicArithmetic_DivisorFrames_IntersectionNumberBaseChange
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericFibreOpenProjective
import Definitions.hex_75.hex_74.Def_Development_AutomorphicArithmetic_DivisorFrames_PointsGenericFibreComponents
import Definitions.hex_05.hex_ea.Def_Development_AutomorphicArithmetic_DivisorFrames_FunctionFieldEssFiniteTypeInt
import Definitions.hex_9f.hex_49.Def_Development_AutomorphicArithmetic_DivisorFrames_IntersectionNumbersAgreeModel
import Definitions.hex_2f.hex_bd.Def_Development_AutomorphicArithmetic_DivisorFrames_DegreeMatchingFamilies
import Definitions.hex_8c.hex_cf.Def_Development_AutomorphicArithmetic_DivisorFrames_NonemptyLevelStructure
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelPointCount
import Definitions.hex_15.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagCompactPoint
import Definitions.hex_20.hex_c4.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelUnfoldingFlag
import Definitions.hex_c1.hex_4f.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelUnfoldingMetric
import Definitions.hex_ba.hex_26.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagMultiplicity
import Definitions.hex_1a.hex_94.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagPrime
import Definitions.hex_a0.hex_bc.Def_Development_AutomorphicArithmetic_LocalEmbeddings_GeoAll
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ConsGeo GlobalTheory.ConsGeo.GenDeg
open MvPolynomial Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs GlobalTheory.Mean4O GlobalTheory.MixedLocalChains

theorem GlobalTheory.ConsGeo.GenDeg.sum_interPoly (hP : GlobalTheory.CovTop.Hypotheses2) (D : D7) (O : Setup D) (Q : MvPolynomial (Rt D.what₂.Tau O.N) ℝ)
    (hQ : Q.IsHomogeneous (dimFl D.what₂.Tau O.N)) :
    ∑ c, (O.var c).interPoly (fun x : Rt D.what₂.Tau O.N => divOf (O.Φ.C c) (O.ex x)) Q = O.Y.chern Q := by sorry
