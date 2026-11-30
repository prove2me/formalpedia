-- Prove2me | Theorems.hex_6a.hex_40.Thm_P2M_UpperTheory_V_abelian__nakayama_9eaafcd1b9e3
-- name    : P2M_UpperTheory_V_abelian__nakayama_9eaafcd1b9e3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:58:18.170967+00:00
-- url     : https://prove2.me/theorems/6a40f7f9-2548-5806-8d89-58ddd2341e2c
-- title:
--   P2 M Upper Theory V abelian  nakayama 9eaafcd1b9e3: P2 M Upper Theory V abelian  nakayama 9eaafcd1b9e3
-- statement:
--   The P2 M Upper Theory V abelian  nakayama 9eaafcd1b9e3 construction uses the P2 M Upper Theory V abelian  nakayama 9eaafcd1b9e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/nakayama.lean#L38-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/nakayama.lean#L38-L72

import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
import Definitions.hex_42.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_nakayama
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries IsLocalRing UpperTheory.V.abelian₂
open IsDiscreteValuationRing (addVal)
open scoped Pointwise TensorProduct Topology

theorem P2M_UpperTheory_V_abelian__nakayama_9eaafcd1b9e3 :
    ∀ (R : Type) [CommRing R] (I : Ideal R) [IsPrecomplete I R] (M : Type) [AddCommGroup M] [Module R M] [IsHausdorff I M],
      (∀ (r : ℕ) (s : Fin r → M), Submodule.span R (Set.range s) ⊔ I • (⊤ : Submodule R M) = ⊤ →
        Submodule.span R (Set.range s) = ⊤) ∧
      (Module.Finite R (M ⧸ I • (⊤ : Submodule R M)) → Module.Finite R M) := by sorry

alias «UpperTheory».«V».«abelian₂».«nakayama» := P2M_UpperTheory_V_abelian__nakayama_9eaafcd1b9e3
