-- Prove2me | Theorems.hex_d1.hex_82.Thm_GlobalTheory_ChainPts_eqChainSt_of_halves
-- name    : GlobalTheory.ChainPts.eqChainSt_of_halves
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T12:30:13.744428+00:00
-- url     : https://prove2.me/theorems/d1829394-35af-5cb8-85b6-c36a02f59cf0
-- title:
--   Chain Pts: eq Chain St of halves
-- statement:
--   The Chain Pts construction uses the eq Chain St of halves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantChainPointsHyp.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantChainPointsHyp.lean#L30-L40

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_ec.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateOneOfPrintedResultsStatement
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelVerticalLettersSetupStatement
import Definitions.hex_df.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHalfOfPrintedResultsStatement
import Definitions.hex_a0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantChainPointsHyp
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory GlobalTheory.ChainPts

theorem GlobalTheory.ChainPts.eqChainSt_of_halves (hA : HTHalfSt) (hB : LatHalfSt) : EqChainSt := by sorry
