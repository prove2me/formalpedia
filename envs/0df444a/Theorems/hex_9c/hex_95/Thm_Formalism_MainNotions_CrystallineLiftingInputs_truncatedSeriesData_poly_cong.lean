-- Prove2me | Theorems.hex_9c.hex_95.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_poly_cong
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.poly_cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:51:50.769124+00:00
-- url     : https://prove2.me/theorems/9c95b737-cab3-552d-9321-75a743d46a1d
-- title:
--   truncated Series Data: poly cong
-- statement:
--   The truncated Series Data construction uses the poly cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L1165-L1218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L1165-L1218

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2

theorem Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.poly_cong {O LL : Type} [CommRing O] [Field LL] [Algebra O LL] {A : Type} [CommRing A] [Algebra O A]
    (hinj : Function.Injective (algebraMap O LL)) (l : ℕ) {d : ℕ} (K0 E : ℕ) (sol : Fin d → ℕ → Fin d → LL)
    (hHH : HM sol * (HM sol)⁻¹ = 1) (a bb : ℕ → Fin d → Fin d → O)
    (ha : ∀ y < K0, ∀ k m, algebraMap O LL (a y k m) = (l : LL) ^ E * PowerSeries.coeff y ((HM sol)⁻¹ k m))
    (hb : ∀ y < K0, ∀ k m', algebraMap O LL (bb y k m') = (l : LL) ^ E * sol k y m') (Φ : A) (m m' : Fin d) :
    ∃ R0 : Polynomial O, ∑ k, (∑ y ∈ Finset.range K0, algebraMap O A (bb y k m') * Φ ^ y) *
        (∑ y ∈ Finset.range K0, algebraMap O A (a y k m) * Φ ^ y) =
      algebraMap O A (if m' = m then (l : O) ^ (2 * E) else 0) + Φ ^ K0 * Polynomial.aeval Φ R0 := by sorry
