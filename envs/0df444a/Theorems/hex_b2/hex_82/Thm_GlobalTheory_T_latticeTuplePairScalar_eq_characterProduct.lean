-- Prove2me | Theorems.hex_b2.hex_82.Thm_GlobalTheory_T_latticeTuplePairScalar_eq_characterProduct
-- name    : GlobalTheory.T.latticeTuplePairScalar_eq_characterProduct
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:44:13.080607+00:00
-- url     : https://prove2.me/theorems/b282b2a0-f325-5d05-90ba-6a8e8ddd333c
-- title:
--   T: lattice Tuple Pair Scalar eq character Product
-- statement:
--   The T construction uses the lattice Tuple Pair Scalar eq character Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTuplePairScalarEqCharacterProductStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTuplePairScalarEqCharacterProductStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bf.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePairScalarEqCharacterProduct
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_ba.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePairScalarEqCharacterProductStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.latticeTuplePairScalar_eq_characterProduct : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => J.Dict std → ∀ (d : Dec J std), ∀ j < D.R.m, d.ScalAt S j) := by sorry
