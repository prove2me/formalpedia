-- Prove2me | Theorems.hex_ab.hex_c4.Thm_Formalism_L2_KerInert_FrLocB_exists_basis
-- name    : Formalism.L2.KerInert.FrLocB.exists_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:29.599858+00:00
-- url     : https://prove2.me/theorems/abc499af-64f2-5950-8972-866d321859b8
-- title:
--   Fr Loc B: exists basis
-- statement:
--   The Fr Loc B construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FrLocB.lean#L418-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FrLocB.lean#L418-L448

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7}

theorem Formalism.L2.KerInert.FrLocB.exists_basis (D : D7) (p : ℕ) [hp : Fact p.Prime] :
    ∃ b : Fin (Fintype.card D.what₂.Tau) → D.host.E, LinearIndependent D.host.K b ∧
      ⊤ ≤ Submodule.span D.host.K (Set.range b) ∧
      (∀ i, ∃ s : ℕ, Nat.Coprime s p ∧ (s : D.host.K) • b i ∈ AAs D) ∧
      ∃ S : ℕ, Nat.Coprime S p ∧ ∀ y ∈ AAs D, ∃ c : Fin (Fintype.card D.what₂.Tau) → 𝓞 D.host.K,
        (S : D.host.K) • y = ∑ i, ((c i : D.host.K)) • b i := by sorry
