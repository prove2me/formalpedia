-- Prove2me | Theorems.hex_98.hex_5f.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_polyH_cons
-- name    : PositivityTheory.RgUd.TP.Nil.Fib2.polyH_cons
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:51:33.909368+00:00
-- url     : https://prove2.me/theorems/985f0b0e-6a84-5af6-86b5-b338f78c273b
-- title:
--   Fib2: poly H cons
-- statement:
--   The Fib2 construction uses the poly H cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/LocallyConstantCosets/FibreQuotientHolds.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/LocallyConstantCosets/FibreQuotientHolds.lean#L83-L85

import Definitions.hex_c0.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_ExistsLiftOfLatticeAverage
import Definitions.hex_0b.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_Imports
import Definitions.hex_f0.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_FibreQuotientHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}

theorem PositivityTheory.RgUd.TP.Nil.Fib2.polyH_cons (t : kˣ) (x : ℝ) (a : List ℝ) (ζ : (Sp k n → ℂ) →ₗ[ℂ] ℂ) :
    polyH t (x :: a) ζ = pullH t (polyH t a ζ) - ((((nabs k t)⁻¹ : ℝ) ^ x : ℝ) : ℂ) • polyH t a ζ := by sorry
