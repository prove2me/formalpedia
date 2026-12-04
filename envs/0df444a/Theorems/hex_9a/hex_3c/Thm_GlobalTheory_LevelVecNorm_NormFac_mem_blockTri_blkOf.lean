-- Prove2me | Theorems.hex_9a.hex_3c.Thm_GlobalTheory_LevelVecNorm_NormFac_mem_blockTri_blkOf
-- name    : GlobalTheory.LevelVecNorm.NormFac.mem_blockTri_blkOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:37:46.527489+00:00
-- url     : https://prove2.me/theorems/9a3c904f-7cd9-5a02-90f5-011d4d868aef
-- title:
--   Norm Fac: mem block Tri blk Of
-- statement:
--   The Norm Fac construction uses the mem block Tri blk Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormFiniteThetaDatumEqIndicatorProduct.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormFiniteThetaDatumEqIndicatorProduct.lean#L26-L29

import Mathlib
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SuppInd
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
import Definitions.hex_94.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormFiniteThetaDatumEqIndicatorProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
open Classical
open GlobalTheory GlobalTheory.LevelVecNorm GlobalTheory.LevelVecNorm.NormFac
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LevelVecNorm.NormFac.mem_blockTri_blkOf {κ : Type} [CommRing κ] {r t : ℕ} (g : GL (Fin r) κ) : g ∈ blockTri (blkOf r t) := by sorry
