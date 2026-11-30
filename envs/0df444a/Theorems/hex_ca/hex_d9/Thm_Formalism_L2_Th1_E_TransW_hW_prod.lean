-- Prove2me | Theorems.hex_ca.hex_d9.Thm_Formalism_L2_Th1_E_TransW_hW_prod
-- name    : Formalism.L2.Th1.E.TransW.hW_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:44:03.200154+00:00
-- url     : https://prove2.me/theorems/cad944ce-f51d-5c52-b7a5-e1e3ee4a7d31
-- title:
--   Trans W: h W prod
-- statement:
--   The Trans W construction uses the h W prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/TransW.lean#L369-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/TransW.lean#L369-L402

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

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
open Formalism.L2.Th1.E.TransW
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
open Classical

theorem Formalism.L2.Th1.E.TransW.hW_prod (hS : AnalyticSysW) (hA : PtWAdd) (hU : Unif l L ι W) (t₀ : ℂ) (M : ℕ) (hM : 0 < M)
    (h0 : (M : ℂ) * t₀ ∈ L.lattice) (h0' : t₀ ∉ L.lattice) (a b p q : ℂ)
    (ha : (M : ℂ) * a ∈ L.lattice) (hb : (M : ℂ) * b ∈ L.lattice) (hp : (M : ℂ) * p ∈ L.lattice)
    (hq : (M : ℂ) * q ∈ L.lattice) (hab : a - (p + q) ∈ L.lattice) (hbb : b - (p - q) ∈ L.lattice)
    (hq' : ptW l L ι W q ≠ 0) (hp' : p + t₀ ∉ L.lattice) :
    Sim (hW l L ι W t₀ a * hW l L ι W t₀ b)
      (C (ι (opU L q (sgStar L) 0) ^ 2) * (C (px W (ptW l L ι W q)) - xT W (ptW l L ι W (p + t₀))) *
        hW l L ι W t₀ p ^ 2) := by sorry
