-- Prove2me | Theorems.hex_56.hex_fc.Thm_GlobalTheory_TwV_DelB_scalAt_all
-- name    : GlobalTheory.TwV.DelB.scalAt_all
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:30:58.891492+00:00
-- url     : https://prove2.me/theorems/56fccf83-971d-580c-a0c9-0b09f1a3390a
-- title:
--   Del B: scal At all
-- statement:
--   The Del B construction uses the scal At all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTuplePairScalarEqCharacterProduct.lean#L14-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTuplePairScalarEqCharacterProduct.lean#L14-L40

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_dc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterDetIdealKernelLatticeLatticeTupleStatement
import Definitions.hex_1b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicCharactersAtDetRationalIsometryRepLevelStatement
import Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanksStatement
import Definitions.hex_ee.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PullbackContractionScalarsIdentityStatement
import Definitions.hex_bf.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePairScalarEqCharacterProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelB
set_option maxHeartbeats 1000000

theorem GlobalTheory.TwV.DelB.scalAt_all : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => J.Dict std → ∀ (d : Dec J std), ∀ j < D.R.m, d.ScalAt S j) := by sorry
