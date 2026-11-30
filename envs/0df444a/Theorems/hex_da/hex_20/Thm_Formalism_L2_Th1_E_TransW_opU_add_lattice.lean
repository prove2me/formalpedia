-- Prove2me | Theorems.hex_da.hex_20.Thm_Formalism_L2_Th1_E_TransW_opU_add_lattice
-- name    : Formalism.L2.Th1.E.TransW.opU_add_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:44:04.440162+00:00
-- url     : https://prove2.me/theorems/da20bfd8-284d-5592-ace1-4bdbf34fda7a
-- title:
--   Trans W: op U add lattice
-- statement:
--   The Trans W construction uses the op U add lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/TransW.lean#L257-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/TransW.lean#L257-L287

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
open Formalism.L2.Th1.E.TransW
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l L ι W}
variable (l L ι W)

theorem Formalism.L2.Th1.E.TransW.opU_add_lattice (t ω : ℂ) (hω : ω ∈ L.lattice) :
    opU L (t + ω) (sgStar L) = fun z =>
      ((Complex.exp (-(Real.pi : ℂ) * Complex.I * (Formalism.L2.Th1.F.altE L t ω : ℂ)))⁻¹ *
        Formalism.L2.Th1.F.semiChar L ω) * opU L t (sgStar L) z := by sorry
