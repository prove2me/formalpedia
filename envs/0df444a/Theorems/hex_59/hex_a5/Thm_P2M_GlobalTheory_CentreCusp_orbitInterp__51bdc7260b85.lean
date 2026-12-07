-- Prove2me | Theorems.hex_59.hex_a5.Thm_P2M_GlobalTheory_CentreCusp_orbitInterp__51bdc7260b85
-- name    : P2M_GlobalTheory_CentreCusp_orbitInterp__51bdc7260b85
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:46.785083+00:00
-- url     : https://prove2.me/theorems/59a5458f-9486-5652-a819-9b6249c108ac
-- title:
--   P2 M Global Theory Centre Cusp orbit Interp  51bdc7260b85: P2 M Global Theory Centre Cusp orbit Interp  51bdc7260b85
-- statement:
--   The P2 M Global Theory Centre Cusp orbit Interp  51bdc7260b85 construction uses the P2 M Global Theory Centre Cusp orbit Interp  51bdc7260b85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCuspCentre.lean#L323-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCuspCentre.lean#L323-L400

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_9e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumRangeBlocks
import Definitions.hex_94.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContDiffAtLogMinorProd
import Definitions.hex_e0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDetGe
import Definitions.hex_a8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsPhlaBound
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsMixedProj
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneAddLeLminorSq
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_64.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DivisionWithBasisOfDivision
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_2a.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPf
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_ff.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory.Up GlobalTheory.PoleDbar GlobalTheory.Up.OrbitInterpolation
open GlobalTheory GlobalTheory.CentreCusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_GlobalTheory_CentreCusp_orbitInterp__51bdc7260b85 (r : ℕ) (X : Data E r) (G : Subgroup (GL (Fin r) E)) (x0 : Frame X.Ψ r) (la : Wt X.Ψ r)
    (ρ0 bb m : ℝ) (h0 : IsOrth X x0) (hd : 1 ≤ dimX X) (hρ0 : 0 < ρ0) (hG : FreeBall X G x0 ρ0)
    (hla : ∃ A : ℝ, ∀ z ∈ OmF X x0, rhF X x0 z ≤ ρ0 → -phla X la (cpt X x0 z) ≤ A)
    (hbb : 4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < bb) (hm : bb + dimX X / ρ0 < m)
    (hcurv : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      m * leviRh X x0 z ξ ≤ leviO X x0 (phla X la) z ξ - leviDens X x0 z ξ)
    (hSS : ∀ P, X.IsBddSec la P → P ∈ X.SS la) :
    ∃ u0 ∈ X.SS la, u0 x0 ≠ 0 ∧ ∀ γ ∈ G, γ ∉ X.Γ → u0 (lact γ x0) = 0 := by sorry

alias «GlobalTheory».«CentreCusp».«orbitInterp'» := P2M_GlobalTheory_CentreCusp_orbitInterp__51bdc7260b85
