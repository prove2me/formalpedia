-- Prove2me | Theorems.hex_a3.hex_f8.Thm_Formalism_L2_G_Pend_subst_linS
-- name    : Formalism.L2.G.Pend.subst_linS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:17:43.918684+00:00
-- url     : https://prove2.me/theorems/a3f85712-ba9a-5117-8336-14c38e00a43c
-- title:
--   Pend: subst lin S
-- statement:
--   The Pend construction uses the subst lin S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SubstZOfXCoordZA.lean#L305-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SubstZOfXCoordZA.lean#L305-L311

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open scoped Kronecker Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
variable {X} {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j La La')

theorem Formalism.L2.G.Pend.subst_linS {K σ τ ι : Type*} [Field K] {a : σ → MvPowerSeries τ K} (ha : MvPowerSeries.HasSubst a)
    (t : Finset ι) (k : ι → K) (f : ι → MvPowerSeries σ K) :
    MvPowerSeries.subst a (∑ i ∈ t, MvPowerSeries.C (k i) * f i) =
      ∑ i ∈ t, MvPowerSeries.C (k i) * MvPowerSeries.subst a (f i) := by sorry
