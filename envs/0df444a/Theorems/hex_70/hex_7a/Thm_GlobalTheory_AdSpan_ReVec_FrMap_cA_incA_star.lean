-- Prove2me | Theorems.hex_70.hex_7a.Thm_GlobalTheory_AdSpan_ReVec_FrMap_cA_incA_star
-- name    : GlobalTheory.AdSpan.ReVec.FrMap.cA_incA_star
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:48:56.590473+00:00
-- url     : https://prove2.me/theorems/707a5afb-265d-5f19-9b5d-e78f230047e3
-- title:
--   Fr Map: c A inc A star
-- statement:
--   The Fr Map construction uses the c A inc A star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FrameAdjointMapReframedHermitianSpace.lean#L45-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FrameAdjointMapReframedHermitianSpace.lean#L45-L45

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapAFrPMulFrPinv
import Definitions.hex_49.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameAdjointMapReframedHermitianSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open GlobalTheory.AdSpan.ReVec
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.AdSpan.ReVec.FrMap.cA_incA_star {D : D7} (e : D.host.E) : cA D (incA D e) = incA D (star e) := by sorry
