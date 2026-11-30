-- Prove2me | Theorems.hex_bd.hex_a3.Thm_UpperTheory_V_Alg_obs_pres
-- name    : UpperTheory.V.Alg.obs_pres
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:11:23.545065+00:00
-- url     : https://prove2.me/theorems/bda397a2-714f-5a1b-87cc-f604b16b9877
-- title:
--   Alg: obs pres
-- statement:
--   The Alg construction uses the obs pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ObsPres.lean#L306-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ObsPres.lean#L306-L392

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_1a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSurj
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_79.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ObsPres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.obs_pres :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (V : Type) [AddCommGroup V] [Module (ResidueField O) V] [Module.Finite (ResidueField O) V],
      (∀ (A : Type) [CommRing A] [Algebra O A] [IsCO O A] (p : A →ₐ[O] R), Function.Surjective p → maximalIdeal A * RingHom.ker p = ⊥ →
        ∀ (κ : Type) [Fintype κ] (ε : κ → A), RingHom.ker p = Ideal.span (Set.range ε) → (∀ c : κ → O, ∑ u, c u • ε u = 0 → ∀ u, c u ∈ maximalIdeal O) →
        ∃ o : κ → V, ∀ c : κ → O, ∑ u, residue O (c u) • o u = 0 →
          ∀ (A' : Type) [CommRing A'] [Algebra O A'] [IsCO O A'] (p' : A →ₐ[O] A') (p'' : A' →ₐ[O] R) (η : A'), Function.Surjective p' → p''.comp p' = p → (∀ x ∈ maximalIdeal A', x * η = 0) → p'' η = 0 →
            (∀ u, p' (ε u) = c u • η) → ∃ s : R →ₐ[O] A', p''.comp s = AlgHom.id O R) →
      ∃ (a : ℕ) (π : MvPowerSeries (Fin a) O →ₐ[O] R) (f : Fin (Module.finrank (ResidueField O) V) → MvPowerSeries (Fin a) O), Function.Surjective π ∧ RingHom.ker π = Ideal.span (Set.range f) ∧
        Nat.card (R →ₐ[O] DualNumber (ResidueField O)) = Nat.card (ResidueField O) ^ a := by sorry
