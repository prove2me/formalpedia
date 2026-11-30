-- Prove2me | Theorems.hex_7c.hex_a4.Thm_GlobalTheory_UnitResidue_exists_unit_hat
-- name    : GlobalTheory.UnitResidue.exists_unit_hat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:16:37.491377+00:00
-- url     : https://prove2.me/theorems/7ca43704-1a0a-53bc-aef5-eb6b30f17bce
-- title:
--   Unit Residue: exists unit hat
-- statement:
--   The Unit Residue construction uses the exists unit hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitChineseRemainder.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitChineseRemainder.lean#L64-L74

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitResidue
open GlobalTheory.AdLat GlobalTheory.AdLat.RootNear

theorem GlobalTheory.UnitResidue.exists_unit_hat (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ)
    (b b' k : 𝓞 E) (h : b * b' = 1 + N * k) :
    ∃ y ∈ intHat F E, ∃ y' ∈ intHat F E, ∃ w ∈ intHat F E, y * y' = 1 ∧
      y = (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (b : E) + (N : RA F E) * w := by sorry
