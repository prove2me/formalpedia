-- Prove2me | Theorems.hex_9a.hex_ea.Thm_GlobalTheory_BSP_WDiv_div_disc
-- name    : GlobalTheory.BSP.WDiv.div_disc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T21:01:25.438586+00:00
-- url     : https://prove2.me/theorems/9aea4ebc-aa13-51b9-a5a2-4837c8d65ffa
-- title:
--   WDiv: div disc
-- statement:
--   The WDiv construction uses the div disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeierstrassDivisionClosedDiscBreuilKisin.lean#L127-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeierstrassDivisionClosedDiscBreuilKisin.lean#L127-L174

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_5b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOnePropertiesStatement
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassDivisionClosedDiscBreuilKisin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.WDiv
variable (l : ℕ) {R : Type} [CommRing R] (ρ : ℝ≥0) (E : R⟦X⟧) (e : ℕ)
variable {l ρ E e}

theorem GlobalTheory.BSP.WDiv.div_disc [hl : Fact l.Prime] (hρ0 : 0 < ρ)
    (hm : ∀ (b : ℕ) (a : R⟦X⟧), Div l ρ E e ((ρ : ℝ) ^ b / (ρ : ℝ) ^ e) (algebraMap R⟦X⟧ _ (X ^ b * a)))
    (y : Disc l (X : R⟦X⟧) ρ) : ∃ (q : Disc l (X : R⟦X⟧) ρ) (c : Fin e → Disc l (0 : R) 1),
      y = toDisc l X ρ E * q + ∑ i, cMap l R ρ (c i) * toDisc l X ρ (X ^ (i : ℕ)) := by sorry
