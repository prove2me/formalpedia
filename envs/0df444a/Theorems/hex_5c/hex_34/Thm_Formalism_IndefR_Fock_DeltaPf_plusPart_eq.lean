-- Prove2me | Theorems.hex_5c.hex_34.Thm_Formalism_IndefR_Fock_DeltaPf_plusPart_eq
-- name    : Formalism.IndefR.Fock.DeltaPf.plusPart_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:30:03.055292+00:00
-- url     : https://prove2.me/theorems/5c34009d-789c-5fdb-ba1c-8f8290c36fab
-- title:
--   Delta Pf: plus Part eq
-- statement:
--   The Delta Pf construction uses the plus Part eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L279-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L279-L289

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL
variable {D : D7} {m n : ℕ}

theorem Formalism.IndefR.Fock.DeltaPf.plusPart_eq (τ : D.what₂.Tau) {P : ℕ} (hm : P ≤ m) (hn : P ≤ n) (a : ℕ → ℕ) :
    (∏ i ∈ Finset.range P, minorPlus (D := D) (m := m) (n := n) τ (i + 1) ^ (a i - if i + 1 < P then a (i + 1) else 0)) =
      psiP τ hm hn (Formalism.GradedWeylDivisibility.hw ℚ le_rfl (fun s : Fin P => a s)) := by sorry
