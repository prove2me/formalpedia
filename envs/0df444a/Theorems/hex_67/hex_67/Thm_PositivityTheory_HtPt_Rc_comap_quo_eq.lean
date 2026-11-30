-- Prove2me | Theorems.hex_67.hex_67.Thm_PositivityTheory_HtPt_Rc_comap_quo_eq
-- name    : PositivityTheory.HtPt.Rc.comap_quo_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:22:31.70601+00:00
-- url     : https://prove2.me/theorems/676757d4-d053-4695-95d4-445639967cf8
-- title:
--   Rc: comap quo eq
-- statement:
--   The Rc construction uses the comap quo eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RangeSubtypeEq.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RangeSubtypeEq.lean#L31-L43

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_b8.hex_50.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RangeSubtypeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {X N Q : Type} [AddCommGroup X] [AddCommGroup N] [AddCommGroup Q]

theorem PositivityTheory.HtPt.Rc.comap_quo_eq (M : Submodule R (N → C)) (ψ : N →+ Q) (K : AddSubgroup N) (e : Q ≃+ N ⧸ K)
    (he : ∀ x, e (ψ x) = (x : N ⧸ K)) :
    M.comap (LinearMap.funLeft R C ψ) =
      (M.comap (pullQ (R := R) K)).map (pbE (C := C) (R := R) e : (N ⧸ K → C) →ₗ[R] (Q → C)) := by sorry
