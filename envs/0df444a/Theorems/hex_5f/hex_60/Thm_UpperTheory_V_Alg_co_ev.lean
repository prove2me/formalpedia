-- Prove2me | Theorems.hex_5f.hex_60.Thm_UpperTheory_V_Alg_co_ev
-- name    : UpperTheory.V.Alg.co_ev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:30.193052+00:00
-- url     : https://prove2.me/theorems/5f604014-298d-4b2e-a769-b3e6ce7ab717
-- title:
--   Alg: co ev
-- statement:
--   The Alg construction uses the co ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/CoEvLow.lean#L78-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/CoEvLow.lean#L78-L133

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.co_ev :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (σ : Type) [Finite σ] (f : R →ₐ[O] R') (a : σ → R'), (∀ s, a s ∈ maximalIdeal R') →
      ∃! F : MvPowerSeries σ R →ₐ[O] R', (∀ x, F (C x) = f x) ∧ ∀ s, F (X s) = a s := by sorry
