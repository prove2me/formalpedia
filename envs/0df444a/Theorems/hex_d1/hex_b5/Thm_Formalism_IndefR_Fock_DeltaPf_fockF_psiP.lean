-- Prove2me | Theorems.hex_d1.hex_b5.Thm_Formalism_IndefR_Fock_DeltaPf_fockF_psiP
-- name    : Formalism.IndefR.Fock.DeltaPf.fockF_psiP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:09:43.863086+00:00
-- url     : https://prove2.me/theorems/d1b5ef63-9951-5d8c-8eeb-cdb7efa757d0
-- title:
--   Delta Pf: fock F psi P
-- statement:
--   The Delta Pf construction uses the fock F psi P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L313-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L313-L316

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

theorem Formalism.IndefR.Fock.DeltaPf.fockF_psiP (τ : D.what₂.Tau) {P : ℕ} (hm : P ≤ m) (hn : P ≤ n) (x : MvPolynomial (Fin P × Fin P) ℚ) :
    fockF (psiP τ hm hn x) (psiP τ hm hn x) = ((Formalism.GradedWeylDivisibility.fockQ x x : ℝ) : ℂ) := by sorry
