-- Prove2me | Theorems.hex_71.hex_13.Thm_Formalism_L2_KerInert_Rep_isComb_smul
-- name    : Formalism.L2.KerInert.Rep.isComb_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:19:57.748645+00:00
-- url     : https://prove2.me/theorems/71130421-4251-5930-8c50-7825d85e23cd
-- title:
--   Rep: is Comb smul
-- statement:
--   The Rep construction uses the is Comb smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepScal.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepScal.lean#L11-L23

import Definitions.hex_6b.hex_f2.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRep
import Definitions.hex_7c.hex_c2.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_IteratedFDerivConstSmul
import Definitions.hex_ca.hex_82.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepScal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Rep
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.MainNotions.FormalGroupSystem (Sys)

theorem Formalism.L2.KerInert.Rep.isComb_smul (D : D7) (T : Tor D) (e : FamE D) {N N' p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
    {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    {F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]} (h : IsComb D T e lam L L' F) {c : ℂ_[p]}
    (hc : ‖c‖ ≤ 1) : IsComb D T e lam L L' (c • F) := by sorry
