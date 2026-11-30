-- Prove2me | Theorems.hex_cb.hex_f9.Thm_UpperTheory_V_KT_gramlow
-- name    : UpperTheory.V.KT.gramlow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:33:04.286886+00:00
-- url     : https://prove2.me/theorems/cbf9bbbf-b65c-5519-9ccc-36cde610ed71
-- title:
--   KT: gramlow
-- statement:
--   The KT construction uses the gramlow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Gramlow.lean#L43-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Gramlow.lean#L43-L60

import Mathlib
import Definitions.hex_df.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_HmkFactor
import Definitions.hex_21.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Gramlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder

theorem UpperTheory.V.KT.gramlow :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ), G.PosDef →
    (∀ c : ι → ℤ, c ≠ 0 → 1 ≤ (fun i => (c i : ℝ)) ⬝ᵥ (G *ᵥ fun i => (c i : ℝ))) →
    1 ≤ (4 * (Fintype.card ι : ℝ)) ^ Fintype.card ι * G.det := by sorry
