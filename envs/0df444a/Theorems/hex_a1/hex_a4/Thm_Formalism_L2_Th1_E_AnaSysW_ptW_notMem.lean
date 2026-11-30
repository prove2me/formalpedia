-- Prove2me | Theorems.hex_a1.hex_a4.Thm_Formalism_L2_Th1_E_AnaSysW_ptW_notMem
-- name    : Formalism.L2.Th1.E.AnaSysW.ptW_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:15:58.110241+00:00
-- url     : https://prove2.me/theorems/a1a461ee-4765-5f22-a24a-5ec4e6cde368
-- title:
--   Ana Sys W: pt W not Mem
-- statement:
--   The Ana Sys W construction uses the pt W not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/AnaSysW.lean#L243-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/AnaSysW.lean#L243-L246

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
variable {l L ι W}

theorem Formalism.L2.Th1.E.AnaSysW.ptW_notMem (hU : Unif l L ι W) (t : ℂ) (ht : t ∉ L.lattice) :
    ptW l L ι W t = .some _ _ (nonsing hU t ht) := by sorry
