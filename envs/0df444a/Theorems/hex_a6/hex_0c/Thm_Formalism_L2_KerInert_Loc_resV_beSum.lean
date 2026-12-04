-- Prove2me | Theorems.hex_a6.hex_0c.Thm_Formalism_L2_KerInert_Loc_resV_beSum
-- name    : Formalism.L2.KerInert.Loc.resV_beSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:07:53.163914+00:00
-- url     : https://prove2.me/theorems/a60cca7d-02e4-5f34-82a6-276e16b7d395
-- title:
--   Loc: res V be Sum
-- statement:
--   The Loc construction uses the res V be Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L303-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L303-L328

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.Loc.resV_beSum {ι κ : Type} [Fintype ι] [Fintype κ] {g : κ → ι} (hg : Function.Injective g)
    {be : MvPowerSeries (Fin 2) (K0 p)} (hbe : BeProp p be) :
    resV (Sum.map g g) (∑ i : ι, sub2 p be (MvPowerSeries.X (Sum.inl i)) (MvPowerSeries.X (Sum.inr i))) =
      ∑ k : κ, sub2 p be (MvPowerSeries.X (Sum.inl k)) (MvPowerSeries.X (Sum.inr k)) := by sorry
