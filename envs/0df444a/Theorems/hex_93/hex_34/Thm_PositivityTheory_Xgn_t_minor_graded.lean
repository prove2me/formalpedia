-- Prove2me | Theorems.hex_93.hex_34.Thm_PositivityTheory_Xgn_t_minor_graded
-- name    : PositivityTheory.Xgn.t_minor_graded
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:07.000916+00:00
-- url     : https://prove2.me/theorems/93344e7f-cbc9-4733-bfcf-f15daea60f44
-- title:
--   Xgn: t minor graded
-- statement:
--   The Xgn construction uses the t minor graded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XMinorGraded.lean#L200-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XMinorGraded.lean#L200-L277

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_f5.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsUniformDenominator
import Definitions.hex_68.hex_5e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XMinorGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory.Xgn.A_minor_graded

theorem PositivityTheory.Xgn.t_minor_graded : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {E : Type} [AddCommGroup E] [Module Ω E] (N M : ℕ) (L : AddSubgroup E), LocFree R N L → ∀ (φ : Fin M → Module.Dual Ω E), GenDual R L φ → ∀ (w : Module.Basis (Fin N) Ω E) (i : Fin N) (I : Fin (i : ℕ) → Fin M) (J : Fin ((i : ℕ) + 1) → Fin M), flagMinor φ w i i.2.le I ≠ 0 → (∀ I', flagMinor φ w i i.2.le I' / flagMinor φ w i i.2.le I ∈ R) → flagMinor φ w ((i : ℕ) + 1) i.2 J ≠ 0 → (∀ J', flagMinor φ w ((i : ℕ) + 1) i.2 J' / flagMinor φ w ((i : ℕ) + 1) i.2 J ∈ R) → {s : Ω | ∃ v ∈ L, (∀ j, i < j → w.repr v j = 0) ∧ w.repr v i = s} = {s : Ω | ∃ a ∈ R, s = a * (flagMinor φ w i i.2.le I / flagMinor φ w ((i : ℕ) + 1) i.2 J)} := by sorry
