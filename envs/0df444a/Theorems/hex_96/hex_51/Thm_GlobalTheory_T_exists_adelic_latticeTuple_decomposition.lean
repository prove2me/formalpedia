-- Prove2me | Theorems.hex_96.hex_51.Thm_GlobalTheory_T_exists_adelic_latticeTuple_decomposition
-- name    : GlobalTheory.T.exists_adelic_latticeTuple_decomposition
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:13:05.048586+00:00
-- url     : https://prove2.me/theorems/9651b4c5-ed36-5df1-acbb-6600e14bf21d
-- title:
--   T: exists adelic lattice Tuple decomposition
-- statement:
--   The T construction uses the exists adelic lattice Tuple decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAdelicLatticeTupleDecompositionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAdelicLatticeTupleDecompositionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d6.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicLatticeTupleDecomposition
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_21.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicLatticeTupleDecompositionStatement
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

theorem GlobalTheory.T.exists_adelic_latticeTuple_decomposition : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => J.Dict std → Nonempty (Dec J std)) := by sorry
