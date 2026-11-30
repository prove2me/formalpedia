-- Prove2me | Theorems.hex_6b.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_fam_eq_famExt_zcomb_4b12d77dd6f6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_fam_eq_famExt_zcomb_4b12d77dd6f6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:48:58.241975+00:00
-- url     : https://prove2.me/theorems/6b247671-7610-5ac9-91ea-74266bc02bb0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel fam eq fam Ext zcomb 4b12d77dd6f6: P2 M Ground Theory Heights  Heights Hilbert Samuel fam eq fam Ext zcomb 4b12d77dd6f6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel fam eq fam Ext zcomb 4b12d77dd6f6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel fam eq fam Ext zcomb 4b12d77dd6f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsConjInvariantHZcomb.lean#L59-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsConjInvariantHZcomb.lean#L59-L118

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_d7.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMonomialShift
import Definitions.hex_51.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturbMonomial
import Definitions.hex_ef.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUpperNormalisation
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_44.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConjInvariantHZcomb
import Theorems.hex_fd.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_apply_175dede7bc86
import Theorems.hex_15.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_basis_49b303483717
import Theorems.hex_7d.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Inter_fam_snoc_zpow_be457e2d980a
import Theorems.hex_16.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_fam_update_eq_snoc_8276b4e1bae1
import Theorems.hex_7f.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_hermLine_eq_of_9e6d78ade988
import Theorems.hex_06.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_hermZpow_47ad9a4aea08
import Theorems.hex_98.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_ofMetrics_fs_afa86c0133a5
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
open GroundTheory.Heights₂.Heights.Inter (famExt famExt_apply famExt_basis hermZpow hermLine_eq_of isSmoothHerm_tensor
  isSmoothHerm_hermZpow fam_update_eq_snoc fam_snoc_zpow isSmoothHerm_ofMetrics_fs)
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ} {P : Ideal (MRing ι)} {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_fam_eq_famExt_zcomb_4b12d77dd6f6 (hI : IsIntersectionFamily I) (hP : IsArithVar P (n + 1)) {A X : HermLine ι}
    (hA : IsSmoothHerm A) (hX : IsSmoothHerm X) (q : ℕ) (T : Finset (Fin (n + 1))) (t : Fin (n + 1) → Fin 2) :
    I P (n + 1) (fun j => if j ∈ T then HermLine.zcomb A X q 1 else ![X, A] (t j)) =
      famExt I P (n + 1) ![X, A] (fun j => if j ∈ T then ![1, (q : ℝ)] else Pi.single (t j) 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«fam_eq_famExt_zcomb» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_fam_eq_famExt_zcomb_4b12d77dd6f6
