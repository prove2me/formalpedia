-- Prove2me | Theorems.hex_4c.hex_d3.Thm_GlobalTheory_T_pullback_scalar_ne_zero_latticeTuple_pair
-- name    : GlobalTheory.T.pullback_scalar_ne_zero_latticeTuple_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:31:55.232364+00:00
-- url     : https://prove2.me/theorems/4cd3ebf3-8c30-58ac-a91d-0874e1e85b5f
-- title:
--   T: pullback scalar ne zero lattice Tuple pair
-- statement:
--   The T construction uses the pullback scalar ne zero lattice Tuple pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PullbackScalarNeZeroLatticeTuplePairStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PullbackScalarNeZeroLatticeTuplePairStatement.lean#L7-L8

import Mathlib
import Definitions.hex_61.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PullbackScalarNeZeroLatticeTuplePair
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_8e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PullbackScalarNeZeroLatticeTuplePairStatement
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

theorem GlobalTheory.T.pullback_scalar_ne_zero_latticeTuple_pair : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => ∀ (d : Dec J std), ∀ j < D.R.m, ∀ (La : (sysS H X std).Lt j) (La' : (sysS H X std).Lt (j + 1)), ((sysS H X std).Pj j).IsLatTup La.2 → ((sysS H X std).Pj (j + 1)).IsLatTup La'.2 → d.sP S j La La' ≠ 0) := by sorry
