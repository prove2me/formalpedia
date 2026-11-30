-- Prove2me | Theorems.hex_6d.hex_41.Thm_Formalism_MainNotions_N_WachTwistedLattices_PowerSeriesTruncation_algHom_coe
-- name    : Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.algHom_coe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:38:45.389018+00:00
-- url     : https://prove2.me/theorems/6d41dd44-7fee-49d7-a2ab-07b7e674c374
-- title:
--   Power Series Truncation: alg Hom coe
-- statement:
--   The Power Series Truncation construction uses the alg Hom coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConstantCoeffAlgHom.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConstantCoeffAlgHom.lean#L36-L48

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.NumberTheory.Padics.MahlerBasis
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.WachTwistedLattices Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
variable {O : Type*} [CommRing O]

theorem Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.algHom_coe (ψ : PowerSeries O →ₐ[O] PowerSeries O) (p : Polynomial O) :
    ψ (p : PowerSeries O) = Polynomial.aeval (ψ X) p := by sorry
