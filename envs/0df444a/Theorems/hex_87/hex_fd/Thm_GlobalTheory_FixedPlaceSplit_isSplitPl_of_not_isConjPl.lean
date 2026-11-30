-- Prove2me | Theorems.hex_87.hex_fd.Thm_GlobalTheory_FixedPlaceSplit_isSplitPl_of_not_isConjPl
-- name    : GlobalTheory.FixedPlaceSplit.isSplitPl_of_not_isConjPl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:11:48.777324+00:00
-- url     : https://prove2.me/theorems/87fde2a3-5675-5b2a-8013-2784e19ae7b5
-- title:
--   Fixed Place Split: is Split Pl of not is Conj Pl
-- statement:
--   The Fixed Place Split construction uses the is Split Pl of not is Conj Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitPlOfNotIsConjPl.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitPlOfNotIsConjPl.lean#L16-L32

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial NumberField
open scoped Classical
open GlobalTheory GlobalTheory.FixedPlaceSplit

theorem GlobalTheory.FixedPlaceSplit.isSplitPl_of_not_isConjPl (D : Formalism.BasicNotions.D7) (w : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.E))
    (h : ¬ Formalism.BasicNotions.IsConjPl D.host w w) : Formalism.BasicNotions.IsSplitPl D.host w := by sorry
