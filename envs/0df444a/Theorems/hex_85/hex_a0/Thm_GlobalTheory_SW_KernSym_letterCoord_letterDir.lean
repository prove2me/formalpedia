-- Prove2me | Theorems.hex_85.hex_a0.Thm_GlobalTheory_SW_KernSym_letterCoord_letterDir
-- name    : GlobalTheory.SW.KernSym.letterCoord_letterDir
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:45:20.767242+00:00
-- url     : https://prove2.me/theorems/85a0f75e-94e8-53bf-962b-af22df049495
-- title:
--   Kern Sym: letter Coord letter Dir
-- statement:
--   The Kern Sym construction uses the letter Coord letter Dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KernInvariantSymmPos.lean#L378-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KernInvariantSymmPos.lean#L378-L382

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)

theorem GlobalTheory.SW.KernSym.letterCoord_letterDir (l l' : Harm.Var X.Ψ q0 X.p0 (Fin n)) :
    letterCoord X hr idx l (letterDir X hr idx l') = if l = l' then 1 else 0 := by sorry
