-- Prove2me | Theorems.hex_a6.hex_b0.Thm_NarrowDNF_HatamiResidual_approxComponent_abs_le
-- name    : NarrowDNF.HatamiResidual.approxComponent_abs_le
-- status  : Proved
-- author  : @chenghua.liu
-- created : 2026-11-13T08:21:38.805745+00:00
-- url     : https://prove2.me/theorems/a6b0ed80-ad42-4c8e-b2a1-9c892c58ee28
-- title:
--   Pointwise size of a restricted adaptive Fourier component
-- statement:
--   Let $I$ be finite, $0<p<1$, $J$ any local activation family, and $f:\{0,1\}^I\to\mathbb R$. For a support $S$, let $F_S$ be its biased Fourier component and let $J_S$ retain only activations indexed inside $S$. Put $\widetilde F_S=E_p[F_S\mid\mathcal F_{J_S}]$. Every input $x$ satisfies
--   $$|\widetilde F_S(x)|\le2^{|S|}|F_S(x)|.$$
--   The bound concerns the actual adaptive atoms, including the revealed input labels; it does not replace them by a fixed-coordinate approximation.
-- source:
--   https://github.com/liuchliuch/narrow-dnf-lean/blob/eecadd6a5ea0a331d6cf9fd5cb39fc6ec854b372/NarrowDNF/HatamiResidual.lean#L304-L340

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_5c.Def_NarrowDNF_Adaptive
import Definitions.hex_43.hex_e6.Def_NarrowDNF_Certificates
import Definitions.hex_a9.hex_82.Def_NarrowDNF_ConditionalExpectation
import Definitions.hex_d7.hex_49.Def_NarrowDNF_CoordinateShift
import Definitions.hex_ed.hex_2f.Def_NarrowDNF_Fourier
import Definitions.hex_ca.hex_bf.Def_NarrowDNF_HatamiActivation
import Definitions.hex_15.hex_51.Def_NarrowDNF_HatamiResidual
import Definitions.hex_8a.hex_77.Def_NarrowDNF_Influence
import Definitions.hex_92.hex_a9.Def_NarrowDNF_LoadTransport
import Definitions.hex_c4.hex_f8.Def_NarrowDNF_ProductMeasure
import Theorems.hex_90.hex_da.Thm_NarrowDNF_Activation_sameAtom_of_active_subset_of_agree
import Theorems.hex_ea.hex_ba.Thm_NarrowDNF_ConditionalExpectation_adaptiveCode_eq_iff
import Theorems.hex_a5.hex_cd.Thm_NarrowDNF_HatamiResidual_conditional_abs_le_card_mul
import Theorems.hex_a9.hex_12.Thm_NarrowDNF_ProductMeasure_expectation_restrict

namespace NarrowDNF
end NarrowDNF

namespace NarrowDNF.Activation
end NarrowDNF.Activation

namespace NarrowDNF.ConditionalExpectation
end NarrowDNF.ConditionalExpectation

namespace NarrowDNF.FiberShift
end NarrowDNF.FiberShift

namespace NarrowDNF.Fourier
end NarrowDNF.Fourier

namespace NarrowDNF.HatamiActivation
end NarrowDNF.HatamiActivation

namespace NarrowDNF.HatamiResidual
end NarrowDNF.HatamiResidual

namespace NarrowDNF.Influence
end NarrowDNF.Influence

namespace NarrowDNF.ProductMeasure
end NarrowDNF.ProductMeasure
noncomputable section
open scoped BigOperators
open NarrowDNF
open NarrowDNF.HatamiResidual
open ProductMeasure
attribute [local instance] Classical.propDecidable
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem NarrowDNF.HatamiResidual.approxComponent_abs_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (J : Activation ι) (f : Cube ι → ℝ) (S : Finset ι) (x : Cube ι) :
    |approxComponent p J f S x| ≤ (2 : ℝ)^S.card * |Fourier.component p f S x| := by sorry
