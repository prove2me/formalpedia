-- Prove2me | Theorems.hex_b7.hex_d5.Thm_UpperTheory_V_Alg_der_extend
-- name    : UpperTheory.V.Alg.der_extend
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:31:19.561889+00:00
-- url     : https://prove2.me/theorems/b7d5ad76-b98a-57a9-9397-ebfc67fe3d6f
-- title:
--   Alg: der extend
-- statement:
--   The Alg construction uses the der extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/DerExtend.lean#L27-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/DerExtend.lean#L27-L96

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_02.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KerPow
import Definitions.hex_cd.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemSpanVariable
import Definitions.hex_ae.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_DerExtend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.der_extend :
    ∀ (O R : Type) [CommRing O] [CommRing R] [Algebra O R] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X] (W : WPres O X R) (h : W.HasOrigin) (Q : Type) [AddCommGroup Q] [Module O Q],
      (∀ D ∈ PtDer (W.originA h) Q, ∃! D' : R →ₗ[O] Q, D' ∈ PtDer (W.origin h) Q ∧ D' ∘ₗ W.A.val.toLinearMap = D) ∧
      ∀ D ∈ PtDer (W.origin h) Q, (∀ s, D (W.z s) = 0) → D = 0 := by sorry
