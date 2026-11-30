-- Prove2me | Theorems.hex_bf.hex_46.Thm_UpperTheory_Reformulated_B_LevelOfCongruence_cu_ex
-- name    : UpperTheory.Reformulated.B.LevelOfCongruence.cu_ex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:26:06.721155+00:00
-- url     : https://prove2.me/theorems/bf467cf6-6ea7-4f4e-989d-59008170cfcd
-- title:
--   Level Of Congruence: cu ex
-- statement:
--   The Level Of Congruence construction uses the cu ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LevelOfCongruence.lean#L23-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LevelOfCongruence.lean#L23-L54

import Mathlib
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_39.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LevelOfCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.LevelOfCongruence.cu_ex :
    ∀ {C R : Type} [inst : CommRing C] [inst_1 : CommRing R] [inst_2 : Algebra C R] [inst_3 : IsLocalRing R] {x : Ideal C},
      UpperTheory.V.CA.IsCplAt x R →
        ∀ {T : Type} [inst_4 : CommRing T] (J : Ideal T) [IsAdicComplete J T] (f : C →+* T),
          x ≤ Ideal.comap f J →
            ∃ (F : R →+* T), F.comp (Algebra.algebraMap C R) = f ∧ IsLocalRing.maximalIdeal R ≤ Ideal.comap F J := by sorry
