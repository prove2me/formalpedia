-- Prove2me | Theorems.hex_53.hex_d3.Thm_GlobalTheory_AdelicScalar_SizeBounds_degAt_le
-- name    : GlobalTheory.AdelicScalar.SizeBounds.degAt_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:00:26.159936+00:00
-- url     : https://prove2.me/theorems/53d37a82-fe92-5422-9e2b-e5965cc45316
-- title:
--   Size Bounds: deg At le
-- statement:
--   The Size Bounds construction uses the deg At le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToNatFloorLe.lean#L92-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToNatFloorLe.lean#L92-L112

import Mathlib
import Definitions.hex_9f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerProductFormula
import Definitions.hex_37.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToNatFloorLe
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
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdelicScalar GlobalTheory.AdelicScalar.SizeBounds

theorem GlobalTheory.AdelicScalar.SizeBounds.degAt_le (D : D7) (i : Fin D.R.m) (b : ℝ) (h : Sizes D i b) (σ : D.what₂.LL →+* ℂ) (ρ : D.what₂.Tau) :
    (degAt D i σ ρ : ℝ) ≤ 3 * (D.R.r : ℝ) * b := by sorry
