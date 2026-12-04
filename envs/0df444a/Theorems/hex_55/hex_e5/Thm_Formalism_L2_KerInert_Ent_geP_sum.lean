-- Prove2me | Theorems.hex_55.hex_e5.Thm_Formalism_L2_KerInert_Ent_geP_sum
-- name    : Formalism.L2.KerInert.Ent.geP_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:16:41.028677+00:00
-- url     : https://prove2.me/theorems/55e5072b-c0ec-560d-be32-7ca85bacdc7a
-- title:
--   Ent: ge P sum
-- statement:
--   The Ent construction uses the ge P sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleThirdOfSecondEleventh.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleThirdOfSecondEleventh.lean#L53-L57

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

theorem Formalism.L2.KerInert.Ent.geP_sum {τ α : Type} (s : Finset α) (a : α → MvPolynomial τ ℂ_[p]) (h : ∀ i ∈ s, GeP (a i)) :
    GeP (∑ i ∈ s, a i) := by sorry
