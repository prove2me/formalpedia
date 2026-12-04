-- Prove2me | Theorems.hex_77.hex_5e.Thm_GlobalTheory_HolRead_Holo_hasStrict_exp_entry
-- name    : GlobalTheory.HolRead.Holo.hasStrict_exp_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:52:30.616023+00:00
-- url     : https://prove2.me/theorems/775e5446-e170-56ec-89fd-e9295d4f7ad9
-- title:
--   Holo: has Strict exp entry
-- statement:
--   The Holo construction uses the has Strict exp entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFramesOfKilledNilpotentDerivativ.lean#L86-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFramesOfKilledNilpotentDerivativ.lean#L86-L97

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HolRead Filter
open scoped Topology Classical
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Holo
variable {E : Type} [Field E] {Ψ : Finset (E →+* ℂ)} {r : ℕ}
open scoped Matrix.Norms.Operator

theorem GlobalTheory.HolRead.Holo.hasStrict_exp_entry (a c : Fin r) :
    HasStrictFDerivAt (fun Z : Fin r → Fin r → ℂ => (NormedSpace.exp (Matrix.of Z) : Matrix (Fin r) (Fin r) ℂ) a c)
      ((ContinuousLinearMap.proj c : (Fin r → ℂ) →L[ℝ] ℂ).comp
        (ContinuousLinearMap.proj a : (Fin r → Fin r → ℂ) →L[ℝ] (Fin r → ℂ))) 0 := by sorry
