-- Prove2me | Theorems.hex_bb.hex_2e.Thm_Formalism_IndefR_Fock_DeltaPf_fockDeltaLow_core
-- name    : Formalism.IndefR.Fock.DeltaPf.fockDeltaLow_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:30:13.090922+00:00
-- url     : https://prove2.me/theorems/bb2eaa6f-8ab3-5e61-b2ab-1a5d33bda9fd
-- title:
--   Delta Pf: fock Delta Low core
-- statement:
--   The Delta Pf construction uses the fock Delta Low core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L362-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L362-L381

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

theorem Formalism.IndefR.Fock.DeltaPf.fockDeltaLow_core (m n : ℕ) (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ)
    (h1 : ∀ τ, p τ + q τ ≤ m) (h2 : ∀ τ, p τ ≤ n ∧ q τ ≤ n) (h3 : ∀ τ, Antitone (ap τ) ∧ Antitone (am τ)) :
    (∏ τ, ((∏ i ∈ Finset.range (p τ), ((ap τ i).factorial : ℝ)) *
        ∏ i ∈ Finset.range (q τ), ((am τ i).factorial : ℝ))) ≤
      (fockF (delta (D := D) (m := m) (n := n) p q ap am) (delta p q ap am)).re := by sorry
