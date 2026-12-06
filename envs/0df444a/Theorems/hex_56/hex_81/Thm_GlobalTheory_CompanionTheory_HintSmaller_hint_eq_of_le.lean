-- Prove2me | Theorems.hex_56.hex_81.Thm_GlobalTheory_CompanionTheory_HintSmaller_hint_eq_of_le
-- name    : GlobalTheory.CompanionTheory.HintSmaller.hint_eq_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:45:16.531562+00:00
-- url     : https://prove2.me/theorems/56812f54-e0eb-5cba-bd81-8fe1645746cc
-- title:
--   Hint Smaller: hint eq of le
-- statement:
--   The Hint Smaller construction uses the hint eq of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HintEqOfLe.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HintEqOfLe.lean#L14-L18

import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_7e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintEqOfLe
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HintSmaller

theorem GlobalTheory.CompanionTheory.HintSmaller.hint_eq_of_le : ∀ {H : Type} [Group H] (K S : Subgroup H) (u : H → ℂ), S ≤ K → S ≤ rStab u →
    S.relIndex K ≠ 0 → (Function.support fun q : H ⧸ S => u q.out).Finite →
    hint K u = ((S.relIndex K : ℂ))⁻¹ * ∑ᶠ q : H ⧸ S, u q.out := by sorry
