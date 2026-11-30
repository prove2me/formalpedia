-- Prove2me | Theorems.hex_d0.hex_30.Thm_UpperTheory_V_Ws_fibCpl
-- name    : UpperTheory.V.Ws.fibCpl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:40.214204+00:00
-- url     : https://prove2.me/theorems/d030cdaa-6b24-4fe1-9bc6-2d4f7fb5ef7e
-- title:
--   Ws: fib Cpl
-- statement:
--   The Ws construction uses the fib Cpl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FibreTraces/ComplOfNil.lean#L133-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FibreTraces/ComplOfNil.lean#L133-L217

import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_8d.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FibreTraces_ComplOfNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg

theorem UpperTheory.V.Ws.fibCpl :
    ∀ {Λ A R : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing A] [Algebra Λ A] [IsNoetherianRing A] [CommRing R] [Algebra Λ R] [IsCO Λ R] [Algebra A R] [IsScalarTower Λ A R],
          (∀ (R' : Type) [CommRing R'] [Algebra Λ R'] [IsCO Λ R'] (g : A →ₐ[Λ] R'), (res Λ R').comp g = (res Λ R).comp (IsScalarTower.toAlgHom Λ A R) →
            ∃! h : R →ₐ[Λ] R', h.comp (IsScalarTower.toAlgHom Λ A R) = g) →
          ((maximalIdeal R).comap (algebraMap A R)).IsMaximal ∧ UpperTheory.V.CA.IsCplAt ((maximalIdeal R).comap (algebraMap A R)) R := by sorry
