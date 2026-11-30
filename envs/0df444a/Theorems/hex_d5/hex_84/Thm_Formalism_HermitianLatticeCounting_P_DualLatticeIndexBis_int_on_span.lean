-- Prove2me | Theorems.hex_d5.hex_84.Thm_Formalism_HermitianLatticeCounting_P_DualLatticeIndexBis_int_on_span
-- name    : Formalism.HermitianLatticeCounting.P.DualLatticeIndexBis.int_on_span
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:31:21.2849+00:00
-- url     : https://prove2.me/theorems/d584b523-1d97-4922-bcb9-52ded7e4c698
-- title:
--   Dual Lattice Index Bis: int on span
-- statement:
--   The Dual Lattice Index Bis construction uses the int on span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/ColonCountWeighted.lean#L708-L723
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/ColonCountWeighted.lean#L708-L723

import Definitions.hex_3e.hex_3a.Def_Formalism_FlagUnipotentLattices_IdealCountLeW
import Definitions.hex_3d.hex_5d.Def_Formalism_HyperbolicPlaceProducts_SecondLevelArithmeticNorm
import Definitions.hex_a3.hex_fa.Def_Lemmata_GeneralBFactSecondMore_Imports
import Definitions.hex_f3.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ColonCountWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HermitianLatticeCounting.S6
open scoped BigOperators
open NumberField
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
open Formalism.HermitianLatticeCounting.P.DualLatticeIndexBis

theorem Formalism.HermitianLatticeCounting.P.DualLatticeIndexBis.int_on_span {V ι : Type*} [AddCommGroup V] [Module ℚ V] (φ : V →ₗ[ℚ] ℚ) (v : ι → V) :
    (∀ y ∈ Submodule.span ℤ (Set.range v), ∃ n : ℤ, φ y = n) ↔ ∀ i, ∃ n : ℤ, φ (v i) = n := by sorry
