-- Prove2me | Theorems.hex_52.hex_57.Thm_GlobalTheory_GLm_Cell_Ov_bt
-- name    : GlobalTheory.GLm.Cell.Ov.bt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:16:36.263424+00:00
-- url     : https://prove2.me/theorems/5257515c-f214-5dd8-8c10-d0a141d0f3b1
-- title:
--   Ov: bt
-- statement:
--   The Ov construction uses the bt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L117-L121

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.Cell.Ov.bt {a b n b' n' : ℕ} {x : Mt g n} {h₁ : Mt g a} {h₂ : Mt g b} (h : Ov a b x h₁ h₂)
    {x' : Mt g n'} {h₂' : Mt g b'} (h' : Ov b b' x' h₂ h₂') (u v u' v' : ℕ)
    (hv : v' < b) (hu : u' < b) (e : u = a + u') (e' : v = a + v') : entN x u v = entN x' u' v' := by sorry
