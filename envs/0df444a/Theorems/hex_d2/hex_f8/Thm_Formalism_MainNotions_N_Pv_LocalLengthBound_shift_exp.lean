-- Prove2me | Theorems.hex_d2.hex_f8.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_shift_exp
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.shift_exp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:06:30.197126+00:00
-- url     : https://prove2.me/theorems/d2f8d4ff-dc19-5d13-9968-f567e9c5964c
-- title:
--   Local Length Bound: shift exp
-- statement:
--   The Local Length Bound construction uses the shift exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/JumpsLetExists.lean#L172-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/JumpsLetExists.lean#L172-L216

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_ce.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemCrit
import Definitions.hex_59.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ConstantCoeffQZeroEqP
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module Formalism.MainNotions.N.Pv.LocalLengthBound.Ser Formalism.MainNotions.N.Pv.LocalLengthBound.MC
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.shift_exp (hs : W.s = 1) (hp : (PD.p : LL) ≠ 0) (T : LocLat G Qp LL O) (c : ZMod n)
    {ζ : LL} (hζ : IsPrimitiveRoot ζ PD.p) (x : W.DD T) (k : ℕ) (hk : W.Q ^ k • x ∈ W.N T)
    (hexp : ∀ j : ℤ, W.levN T c ζ ⟨W.Q ^ k • x, hk⟩ j ∈ Formalism.MainNotions.WachCoordinates.FilLev W T c 0 ((k : ℤ) - j))
    (k' : ℕ) (hk' : W.Q ^ k' • x ∈ W.N T) :
    ∀ j : ℤ, W.levN T c ζ ⟨W.Q ^ k' • x, hk'⟩ j ∈ Formalism.MainNotions.WachCoordinates.FilLev W T c 0 ((k' : ℤ) - j) := by sorry
