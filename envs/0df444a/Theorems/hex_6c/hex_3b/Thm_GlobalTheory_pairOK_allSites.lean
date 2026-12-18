-- Prove2me | Theorems.hex_6c.hex_3b.Thm_GlobalTheory_pairOK_allSites
-- name    : GlobalTheory.pairOK_allSites
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:57:54.429298+00:00
-- url     : https://prove2.me/theorems/6c3bea0b-4020-5086-a524-580c2e07ed18
-- title:
--   Global Theory: pair OK all Sites
-- statement:
--   The Global Theory construction uses the pair OK all Sites property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteLatticeTuplePairsAdmissible.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteLatticeTuplePairsAdmissible.lean#L23-L47

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_59.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerThEntireAlgCoef
import Definitions.hex_60.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiDetIdAndChiFacAlg
import Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitDetFrameMatrixOfCharts
import Definitions.hex_a6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MovedPairDatumDependsOnlyOnReaderLevelStatement
import Definitions.hex_29.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeSelfDualEvenRankAtSiteStatement
import Definitions.hex_4a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePairScalarMemAlgebraicClosureStatement
import Definitions.hex_9a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteFiniteDataLevelPosBadPrimeFactorsStatement
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrameLocalLatticeSpanKernelLatticeZeroStatement
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrameLocalLatticeSpanKernelLatticeSuccStatement
import Definitions.hex_98.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteBaseDatumIntegralOffBadPrimesStatement
import Definitions.hex_7f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteLatticeTuplePairsAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
open Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory

theorem GlobalTheory.pairOK_allSites : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => J.Dict std → S.Pair) := by sorry
