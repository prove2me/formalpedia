-- Prove2me | Theorems.hex_50.hex_f8.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_sum4
-- name    : Formalism.L2.KerInert.IntegralOrthonormalChange.sum4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:43:49.522823+00:00
-- url     : https://prove2.me/theorems/50f8346e-587b-5203-a519-9f077cfe6582
-- title:
--   Integral Orthonormal Change: sum4
-- statement:
--   The Integral Orthonormal Change construction uses the sum4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntBasis.lean#L205-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntBasis.lean#L205-L212

import Definitions.hex_2e.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBasis
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_20.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntRing
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
open Formalism.L2.KerInert.IntegralOrthonormalChange
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.IntegralOrthonormalChange.sum4 {α β γ κ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype κ] [AddCommMonoid M]
    (f : α → β → γ → κ → M) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by sorry
