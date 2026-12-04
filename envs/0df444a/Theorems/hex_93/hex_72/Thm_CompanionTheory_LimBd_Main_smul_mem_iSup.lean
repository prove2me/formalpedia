-- Prove2me | Theorems.hex_93.hex_72.Thm_CompanionTheory_LimBd_Main_smul_mem_iSup
-- name    : CompanionTheory.LimBd.Main.smul_mem_iSup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:06:01.822116+00:00
-- url     : https://prove2.me/theorems/9372369c-896e-50ec-a97b-40d4f3c5227e
-- title:
--   Main: smul mem i Sup
-- statement:
--   The Main construction uses the smul mem i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SchurLimitBounds/ZuckermanDuality/Assemble.lean#L157-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SchurLimitBounds/ZuckermanDuality/Assemble.lean#L157-L178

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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
variable {ε : Fin (2 * r + k + 1) → Bool} {μ μ' : Fin (2 * r + k + 1) → ℝ}

theorem CompanionTheory.LimBd.Main.smul_mem_iSup {lam : Fin (2 * r + k + 1) → ℝ} {e : ℝ} {ψ : B.Mat k r → ℂ} (hψ : ψ ∈ SpanBox k r ε lam e)
    (T : Wq →L[ℂ] Wp) : (fun g => ψ g • T) ∈ ⨆ ν : Box lam e, Wsp k r Wp Wq ε ν := by sorry
