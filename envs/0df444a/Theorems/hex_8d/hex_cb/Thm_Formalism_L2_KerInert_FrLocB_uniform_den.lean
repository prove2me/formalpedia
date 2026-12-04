-- Prove2me | Theorems.hex_8d.hex_cb.Thm_Formalism_L2_KerInert_FrLocB_uniform_den
-- name    : Formalism.L2.KerInert.FrLocB.uniform_den
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:18.470986+00:00
-- url     : https://prove2.me/theorems/8dcb2754-df67-5b76-b3f0-a63ea4dff980
-- title:
--   Fr Loc B: uniform den
-- statement:
--   The Fr Loc B construction uses the uniform den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FrLocB.lean#L127-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FrLocB.lean#L127-L158

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
variable {K : Type*} [Field K] [NumberField K]
attribute [local instance] spanPrime

theorem Formalism.L2.KerInert.FrLocB.uniform_den {V : Type*} [AddCommGroup V] [Module K V] (p : ℕ) {n : ℕ} (b : Fin n → V) (T : Finset V)
    (h : ∀ y ∈ T, ∃ s : ℕ, Nat.Coprime s p ∧ ∃ c : Fin n → 𝓞 K, (s : K) • y = ∑ i, ((c i : K)) • b i) :
    ∃ S : ℕ, Nat.Coprime S p ∧ ∀ y ∈ AddSubgroup.closure (T : Set V),
      ∃ c : Fin n → 𝓞 K, (S : K) • y = ∑ i, ((c i : K)) • b i := by sorry
