-- Prove2me | Theorems.hex_a4.hex_91.Thm_GlobalTheory_T_chern_model_root_consistent
-- name    : GlobalTheory.T.chern_model_root_consistent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:26:50.70089+00:00
-- url     : https://prove2.me/theorems/a491d075-b98b-5834-a8c0-e2a6fa6b0623
-- title:
--   T: chern model root consistent
-- statement:
--   The T construction uses the chern model root consistent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernModelRootConsistent.lean#L144-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernModelRootConsistent.lean#L144-L171

import Mathlib
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_4c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleModelCommutesStatement
import Definitions.hex_76.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousCollapseQ
import Definitions.hex_fc.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteLengthOfIsTorsion
import Definitions.hex_be.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernEvaluationCollapseVerticalStatement
import Definitions.hex_e2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportional
import Definitions.hex_87.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimComponent
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_21.hex_ad.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsSum
import Definitions.hex_01.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernModelRootConsistent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
set_option maxHeartbeats 400000

theorem GlobalTheory.T.chern_model_root_consistent : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.RegularAlteration → GlobalTheory.Published.ScholzeWeinsteinB → GlobalTheory.Published.PrismaticDieudonnePerfd → AtAll fun _ O _ _ _ _ jc z => Cons (mdlOf z jc) (rootOf z jc) O.Y.chern := by sorry
