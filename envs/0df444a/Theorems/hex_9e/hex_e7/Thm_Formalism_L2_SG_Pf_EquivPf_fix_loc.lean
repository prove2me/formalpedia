-- Prove2me | Theorems.hex_9e.hex_e7.Thm_Formalism_L2_SG_Pf_EquivPf_fix_loc
-- name    : Formalism.L2.SG.Pf.EquivPf.fix_loc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:07:48.064156+00:00
-- url     : https://prove2.me/theorems/9ee7b6ef-5200-5b88-9ed1-e1a947e85da5
-- title:
--   Equiv Pf: fix loc
-- statement:
--   The Equiv Pf construction uses the fix loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EquivPf.lean#L115-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EquivPf.lean#L115-L137

import Mathlib
import Definitions.hex_4f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorPf
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf.WFL
open Matrix
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.EquivPf
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.EquivPf.fix_loc {n : ℕ} (hn : n = 2 * r + k + 1) (ε : Fin n → Bool) (Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ)
    (Qi : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ) (h1 : Qi * Q = 1) (h2 : Q * Qi = 1)
    (hg : Qᴴ * Formalism.REAL.Jm ε * Q = Hpk k r) (e f : Fin r → Fin n → ℂ) (c d : Fin r → ℂ) (hc : ∀ a, c a ≠ 0)
    (hd : ∀ a, d a ≠ 0) (hcolE : ∀ a, Q *ᵥ Pi.single (eI k r a) 1 = c a • e a)
    (hcolF : ∀ a, Q *ᵥ Pi.single (esI k r a) 1 = d a • f a) (z : Fin n → ℂ)
    {h : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hh : h ∈ UWset k r (Qi *ᵥ z)) :
    (∀ a, (Q * h * Qi) *ᵥ e a = e a) ∧ (∀ a, (Q * h * Qi) *ᵥ f a = f a) ∧ (Q * h * Qi) *ᵥ z = z := by sorry
