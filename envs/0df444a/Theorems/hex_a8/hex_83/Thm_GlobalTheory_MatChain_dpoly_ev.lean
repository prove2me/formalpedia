-- Prove2me | Theorems.hex_a8.hex_83.Thm_GlobalTheory_MatChain_dpoly_ev
-- name    : GlobalTheory.MatChain.dpoly_ev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:10:44.630955+00:00
-- url     : https://prove2.me/theorems/a883cebc-4827-5809-b217-b33c69df8f37
-- title:
--   Mat Chain: dpoly ev
-- statement:
--   The Mat Chain construction uses the dpoly ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantCoeffInvariantOperatorAlongMatrix.lean#L234-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantCoeffInvariantOperatorAlongMatrix.lean#L234-L251

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_2d.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FoldPermutation
import Definitions.hex_27.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_FormalGroupLawPointMaps
import Definitions.hex_56.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffInvariantOperatorAlongMatrix
import Theorems.hex_bd.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_jac_F

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MatChain
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB Formalism.L2.Pj GlobalTheory.DerivEndo
open ReciprocityTheory.ChartRestriction.G.TB.LogPf (Jac Ar jac_F)
variable {k : Type} [CommRing k] {d n : ℕ}
variable (G : FGLaw k d) (j : Fin n) (v : Fin d → k)
variable {G j v}
open Formalism.MainNotions.ModuliIntegralCharts.H1.FormalGroupCopies

theorem GlobalTheory.MatChain.dpoly_ev (G : FGLaw k d) {ι κ : Type} [Fintype ι] [Fintype κ] (cp : ι → Fin n) (u : ι → Fin d → k)
    {M : Fin n → Pt k n d} (hM : NoConst M) (co : ι → κ → k) (t : ι → κ → ι)
    (h : ∀ l g, DofN G.F (cp l) (u l) (ev M g) = ev M (∑ b, C (co l b) * DofN G.F (cp (t l b)) (u (t l b)) g))
    (P : MvPolynomial ι k) (g : PS k n d) :
    DpolyN G.F cp u P (ev M g) = ev M (DpolyN G.F cp u
      (MvPolynomial.aeval (fun l => ∑ b, MvPolynomial.C (co l b) * MvPolynomial.X (t l b)) P) g) := by sorry
