-- Prove2me | Theorems.hex_c0.hex_aa.Thm_GlobalTheory_MaxCusp_exists_fz_eq
-- name    : GlobalTheory.MaxCusp.exists_fz_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:10:35.754535+00:00
-- url     : https://prove2.me/theorems/c0aa8d84-21ea-53a5-b0cf-46e65c129480
-- title:
--   Max Cusp: exists fz eq
-- statement:
--   The Max Cusp construction uses the exists fz eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L173-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L173-L182

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)

theorem GlobalTheory.MaxCusp.exists_fz_eq {g : ℕ} (hg : 0 < g) :
    ∃ e : Basis (Fin (d * d * Fintype.card X.Ψ)) ℝ (hermSub X.Ψ d),
      Submodule.span ℤ (Set.range e) = latZ X d g ∧
      ∀ (u : Fin d → Fin r → E) χ, IsHerm χ → IsFreqZ X g χ → ∀ G x,
        fz X u g χ G x = cubeCoeff e (orb X u G x) (form X χ) := by sorry
