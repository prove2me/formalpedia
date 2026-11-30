-- Prove2me | Theorems.hex_d8.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_famExt_div_4355e2b687de
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_famExt_div_4355e2b687de
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:27:58.571688+00:00
-- url     : https://prove2.me/theorems/d82739f3-60d6-524c-8a6d-95f817cf7c7b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel ZComb Limit fam Ext div 4355e2b687de: P2 M Ground Theory Heights  Heights Hilbert Samuel ZComb Limit fam Ext div 4355e2b687de
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel ZComb Limit fam Ext div 4355e2b687de construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel ZComb Limit fam Ext div 4355e2b687de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZCombLimit.lean#L143-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZCombLimit.lean#L143-L158

import Mathlib
import Definitions.hex_49.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZCombLimit
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_a7.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreDim
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_e0.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZCombLimit
import Theorems.hex_fd.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_apply_175dede7bc86
import Theorems.hex_15.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_basis_49b303483717
import Theorems.hex_7d.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Inter_fam_snoc_zpow_be457e2d980a
import Theorems.hex_16.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_fam_update_eq_snoc_8276b4e1bae1
import Theorems.hex_7f.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_hermLine_eq_of_9e6d78ade988
import Theorems.hex_06.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_hermZpow_47ad9a4aea08
import Theorems.hex_af.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_tensor_ef70dcc84f59

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.Inter (famExt famExt_apply famExt_basis hermZpow hermLine_eq_of isSmoothHerm_tensor
  isSmoothHerm_hermZpow fam_update_eq_snoc fam_snoc_zpow)
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZCombLimit
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {J : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ} {P : Ideal (MRing ι)} {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_famExt_div_4355e2b687de (e : Fin 2 → HermLine ι) (k p q : ℕ) (hq : 0 < q) :
    famExt J P n e (fun _ => ![(((q : ℤ) - k * p : ℤ) : ℝ), ((p : ℤ) : ℝ)]) / (q : ℝ) ^ n =
      famExt J P n e (fun _ => ![1 - k * ((p : ℝ) / q), (p : ℝ) / q]) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZCombLimit».«famExt_div» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_famExt_div_4355e2b687de
