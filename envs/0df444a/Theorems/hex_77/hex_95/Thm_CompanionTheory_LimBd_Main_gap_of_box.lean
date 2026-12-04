-- Prove2me | Theorems.hex_77.hex_95.Thm_CompanionTheory_LimBd_Main_gap_of_box
-- name    : CompanionTheory.LimBd.Main.gap_of_box
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:05:40.193296+00:00
-- url     : https://prove2.me/theorems/77958921-78bb-5dec-9265-62a47c150973
-- title:
--   Main: gap of box
-- statement:
--   The Main construction uses the gap of box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SchurLimitBounds/ZuckermanDuality/Assemble.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SchurLimitBounds/ZuckermanDuality/Assemble.lean#L25-L32

import Definitions.hex_0a.hex_93.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_ZuckDualTOfZuckDual
import Definitions.hex_69.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPf
import Definitions.hex_5c.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPfKFin
import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.LimBd CompanionTheory.LimBd.Main
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP PI.UpqRep Matrix
open scoped InnerProductSpace

theorem CompanionTheory.LimBd.Main.gap_of_box {n : ℕ} {ε : Fin n → Bool} {lam μ : Fin n → ℝ} {c h h₀ : ℝ} (hμ : μ ∈ Box lam c)
    (hg : PI.ZuckTensor.GapAtLeast ε lam h) (hh : h₀ + 2 * c ≤ h) : PI.ZuckTensor.GapAtLeast ε μ h₀ := by sorry
