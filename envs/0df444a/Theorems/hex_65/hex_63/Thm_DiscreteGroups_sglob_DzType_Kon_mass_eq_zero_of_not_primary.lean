-- Prove2me | Theorems.hex_65.hex_63.Thm_DiscreteGroups_sglob_DzType_Kon_mass_eq_zero_of_not_primary
-- name    : DiscreteGroups.sglob.DzType.Kon.mass_eq_zero_of_not_primary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:20:41.310781+00:00
-- url     : https://prove2.me/theorems/6563e6b3-9db8-402b-9d48-aa3e40f88e26
-- title:
--   Kon: mass eq zero of not primary
-- statement:
--   The Kon construction uses the mass eq zero of not primary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MassEqZeroOfNotPrimary.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MassEqZeroOfNotPrimary.lean#L61-L70

import Mathlib
import Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour
import Definitions.hex_d6.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_MassEqZeroOfNotPrimary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {F : Type} [Field F] [Finite F]

theorem DiscreteGroups.sglob.DzType.Kon.mass_eq_zero_of_not_primary (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hn : 0 < Module.finrank F V) (θ : AlgebraicClosure F →* ℂ) (k : ℕ) (P : F[X])
    (hP : ¬ ∃ (f : F[X]) (m : ℕ), f.Monic ∧ Irreducible f ∧ 0 < m ∧ P = f ^ m) :
    mass (psi (rootSum θ k) V) P = 0 := by sorry
