-- Prove2me | Theorems.hex_ca.hex_e7.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_integral_coordinate_of_relation
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.integral_coordinate_of_relation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:41:54.785761+00:00
-- url     : https://prove2.me/theorems/cae7decd-b02a-4f36-a6ca-b87e0753c5ee
-- title:
--   Local Length Bound: integral coordinate of relation
-- statement:
--   The Local Length Bound construction uses the integral coordinate of relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/IdempotentMemInvariantsLetter.lean#L1150-L1236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/IdempotentMemInvariantsLetter.lean#L1150-L1236

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.WachCoordinates Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL] [IsDomain O]
  [IsPrincipalIdealRing O] [IsFractionRing O LL]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.integral_coordinate_of_relation (hinj : Function.Injective (algebraMap O LL)) {Q : Type} [AddCommGroup Q]
    [Module LL Q] {N : ℕ} (lam : Fin N → Q) (vbar : Q) (Rm R₀ : ℕ) (hR₀ : R₀ < Rm)
    (P : ℕ → LL) (hP : P R₀ ≠ 0) (cc : ℕ → Fin N → LL)
    (hrel : ∀ R < Rm, P R • vbar = ∑ k, cc R k • lam k) (L : LL)
    (hSL : ∀ (mm : Fin N → O) (θ : LL), (∀ R < Rm, ∑ k, algebraMap O LL (mm k) * cc R k = θ * P R) →
      ∃ o : O, algebraMap O LL o = L * θ) :
    ∃ o : Fin N → O, L • vbar = ∑ k, algebraMap O LL (o k) • lam k := by sorry
