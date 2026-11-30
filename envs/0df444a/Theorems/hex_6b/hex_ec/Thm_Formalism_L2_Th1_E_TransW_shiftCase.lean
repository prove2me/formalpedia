-- Prove2me | Theorems.hex_6b.hex_ec.Thm_Formalism_L2_Th1_E_TransW_shiftCase
-- name    : Formalism.L2.Th1.E.TransW.shiftCase
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:44:04.912259+00:00
-- url     : https://prove2.me/theorems/6bec9966-44a5-5be1-8799-50f2928e0969
-- title:
--   Trans W: shift Case
-- statement:
--   The Trans W construction uses the shift Case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/TransW.lean#L489-L600
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/TransW.lean#L489-L600

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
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
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open TransW
open Formalism.L2.Th1.E.TransW
variable {l : ℕ} [Fact l.Prime] {L : PeriodPair} {ι : ℂ ≃+* ℂ_[l]} {W : WeierstrassCurve ℂ_[l]}
open Classical

theorem Formalism.L2.Th1.E.TransW.shiftCase (hS : AnalyticSysW) (hA : PtWAdd) (hZ : PtWZero) (hU : Unif l L ι W) (hW : IntCurve W)
    (ω₀ : ℂ) (hω : ω₀ ∈ L.lattice) (hω2 : ω₀ / 2 ∉ L.lattice)
    (hx : ‖px W (ptW l L ι W (ω₀ / 2))‖ ≤ 1)
    (hOne : OneUnit (inW l ι W (th0 L (ω₀ / 2)))) (s : ℂ) (N : ℕ) (hN : 0 < N) (hlN : ¬ l ∣ N)
    (hodd : ¬ 2 ∣ N) (hNs : (N : ℂ) * s ∈ L.lattice) : GaussOne (TransW.hW l L ι W (ω₀ / 2) s) := by sorry
