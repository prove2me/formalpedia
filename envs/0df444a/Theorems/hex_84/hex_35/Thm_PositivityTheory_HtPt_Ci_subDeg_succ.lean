-- Prove2me | Theorems.hex_84.hex_35.Thm_PositivityTheory_HtPt_Ci_subDeg_succ
-- name    : PositivityTheory.HtPt.Ci.subDeg_succ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:55:10.862855+00:00
-- url     : https://prove2.me/theorems/8435fb24-809d-5358-a8f9-425825cb3e45
-- title:
--   Ci: sub Deg succ
-- statement:
--   The Ci construction uses the sub Deg succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CiGrAlg.lean#L203-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CiGrAlg.lean#L203-L254

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_0d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundlesStatement
import Definitions.hex_aa.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiGrAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {n : ℕ}

theorem PositivityTheory.HtPt.Ci.subDeg_succ [FiniteDimensional K V] (C : ACurve K) {Λ : C.I → AddSubgroup V} (hΛ : IsBun C Λ)
    (β : Module.Basis (Fin n) K V) (b : C.I → Module.Basis (Fin n) K V) (hb : ∀ i, IsLatOf C i (b i) (Λ i))
    (s : Fin n) (tri : ∀ i (k l : Fin n), k ≤ s → k < l → β.repr (b i k) l = 0) :
    (∀ i, β.repr (b i s) s ≠ 0) ∧ {i | C.v i (β.repr (b i s) s) ≠ 1}.Finite ∧
      subDeg C Λ (Submodule.span K (β '' {k | (k : ℕ) < s + 1})) -
          subDeg C Λ (Submodule.span K (β '' {k | (k : ℕ) < s})) =
        ∑ᶠ i, (C.w i : ℤ) * WithZero.log (C.v i (β.repr (b i s) s)) := by sorry
