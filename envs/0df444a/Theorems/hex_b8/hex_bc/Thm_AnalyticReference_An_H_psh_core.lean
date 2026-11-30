-- Prove2me | Theorems.hex_b8.hex_bc.Thm_AnalyticReference_An_H_psh_core
-- name    : AnalyticReference.An.H.psh_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:16:39.176591+00:00
-- url     : https://prove2.me/theorems/b8bcbfd0-469b-5aaa-9784-7f1c60cf888a
-- title:
--   H: psh core
-- statement:
--   The H construction uses the psh core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/AnalyticAtDet.lean#L53-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/AnalyticAtDet.lean#L53-L119

import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Definitions.hex_a0.hex_f0.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtDet
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm Filter Topology Matrix
open scoped ComplexOrder MatrixOrder
variable {n k r : ℕ}

theorem AnalyticReference.An.H.psh_core {τ : (Fin n → ℂ) → Matrix (Fin k) (Fin k) ℂ} {V : (Fin n → ℂ) → Matrix (Fin r) (Fin k) ℂ}
    {f : (Fin n → ℂ) → ℝ} (d : ℝ) (hτ : ∀ p q, AnalyticAt ℂ (fun u => τ u p q) 0)
    (hV : ∀ p q, AnalyticAt ℂ (fun u => V u p q) 0) (hV0 : Function.Injective (V 0).vecMul)
    (hpos : ∀ᶠ u in 𝓝 0, ((τ u).map Complex.im).PosDef) (hf : ContDiffAt ℝ 2 f 0)
    (he : ∀ᶠ u in 𝓝 0, (V u * (((τ u).map Complex.im).map Complex.ofReal)⁻¹ * (V u)ᴴ).PosDef →
      f u = d + Real.log (V u * (((τ u).map Complex.im).map Complex.ofReal)⁻¹ * (V u)ᴴ).det.re) : PshAt0 f := by sorry
