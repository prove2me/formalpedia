-- Prove2me | Theorems.hex_77.hex_09.Thm_Formalism_L2_KerInert_Ent_geZ_iff
-- name    : Formalism.L2.KerInert.Ent.geZ_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:15:20.685019+00:00
-- url     : https://prove2.me/theorems/77095668-5094-5799-9932-d1fa34d9250e
-- title:
--   Ent: ge Z iff
-- statement:
--   The Ent construction uses the ge Z iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleThirdOfSecondEleventh.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleThirdOfSecondEleventh.lean#L14-L26

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Definitions.hex_ce.hex_1c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleThirdOfSecondEleventh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.L2.PairingIndexBounds.PowerSeriesNecessity Finset
attribute [local instance] Formalism.L2.G.Pend.wittFractionAlgebraCp
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Ent
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.Ent.geZ_iff (x : ℂ_[p]) : GeZ x ↔ x ∈ Formalism.L2.G.Pend.OcC p := by sorry
