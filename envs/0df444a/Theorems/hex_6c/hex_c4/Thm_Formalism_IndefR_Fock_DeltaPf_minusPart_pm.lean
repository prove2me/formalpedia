-- Prove2me | Theorems.hex_6c.hex_c4.Thm_Formalism_IndefR_Fock_DeltaPf_minusPart_pm
-- name    : Formalism.IndefR.Fock.DeltaPf.minusPart_pm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:30:11.723447+00:00
-- url     : https://prove2.me/theorems/6cc499fc-1579-5ef3-a736-0701b1338363
-- title:
--   Delta Pf: minus Part pm
-- statement:
--   The Delta Pf construction uses the minus Part pm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L291-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L291-L305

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

theorem Formalism.IndefR.Fock.DeltaPf.minusPart_pm (τ : D.what₂.Tau) (P : ℕ) {Q : ℕ} (hm : P + Q ≤ m) (hn : Q ≤ n) (a : ℕ → ℕ) :
    PmEq (∏ i ∈ Finset.range Q,
        minorMinus (D := D) (m := m) (n := n) τ P (i + 1) ^ (a i - if i + 1 < Q then a (i + 1) else 0))
      (psiM τ P hm hn (Formalism.GradedWeylDivisibility.hw ℚ le_rfl (fun s : Fin Q => a s))) := by sorry
