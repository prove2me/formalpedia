-- Prove2me | Theorems.hex_58.hex_88.Thm_Formalism_L2_Th1_E_TransW_two_mem
-- name    : Formalism.L2.Th1.E.TransW.two_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:37:13.163106+00:00
-- url     : https://prove2.me/theorems/5888e3ef-c176-47a2-bf54-ff71024cf4cd
-- title:
--   Trans W: two mem
-- statement:
--   The Trans W construction uses the two mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/TransW.lean#L438-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/TransW.lean#L438-L444

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_de.hex_42.Thm_Formalism_ELL_VeluCoordinateMaps_two_mem
import Theorems.hex_a7.hex_38.Thm_Formalism_ELL_WeierstrassChordSeries_two_mem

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

theorem Formalism.L2.Th1.E.TransW.two_mem {t : ℂ} {N : ℕ} (h : (N : ℂ) * t ∈ L.lattice) : ((2 * N : ℕ) : ℂ) * t ∈ L.lattice := by sorry
