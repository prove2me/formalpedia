-- Prove2me | Theorems.hex_b3.hex_cc.Thm_GlobalTheory_ShFam_Pad_HTBound_htBound
-- name    : GlobalTheory.ShFam.Pad.HTBound.htBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:39:00.478303+00:00
-- url     : https://prove2.me/theorems/b3ccfadb-385e-508a-ab3e-2b9bae6f7401
-- title:
--   HTBound: ht Bound
-- statement:
--   The HTBound construction uses the ht Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ScaleZeroComp.lean#L321-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ScaleZeroComp.lean#L321-L409

import Mathlib
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRepresentableFiniteFreeStatement
import Definitions.hex_ac.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocommStatement
import Definitions.hex_b3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowEqScaleAndExistsUniqueTorsion
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingHenselianAndSmoothPointsLift
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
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
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.HTBound

theorem GlobalTheory.ShFam.Pad.HTBound.htBound : HTBoundSt := by sorry
