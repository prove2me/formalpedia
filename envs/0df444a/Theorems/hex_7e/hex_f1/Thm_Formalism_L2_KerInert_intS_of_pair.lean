-- Prove2me | Theorems.hex_7e.hex_f1.Thm_Formalism_L2_KerInert_intS_of_pair
-- name    : Formalism.L2.KerInert.intS_of_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:35:38.500506+00:00
-- url     : https://prove2.me/theorems/7ef12ed1-aa0c-5d9f-b165-541db8e642cd
-- title:
--   Ker Inert: int S of pair
-- statement:
--   The Ker Inert construction uses the int S of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntAsm.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntAsm.lean#L15-L21

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_3e.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntAsm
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker

theorem Formalism.L2.KerInert.intS_of_pair (hPair : PairFact) {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [Fact p.Prime]
    {lam : Qbar →+* ℂ_[p]} {N N' : ℕ}
    {L L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' L₁' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (hE : EqAt D p L L₁) (hE' : EqAt D p L' L₁') {F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]}
    (h : IntS D (tor0 D cc δ) p lam L₁ L₁' F) : IntS D (tor0 D cc δ) p lam L L' F := by sorry
