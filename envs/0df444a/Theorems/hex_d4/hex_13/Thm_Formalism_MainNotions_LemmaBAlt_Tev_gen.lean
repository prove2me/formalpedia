-- Prove2me | Theorems.hex_d4.hex_13.Thm_Formalism_MainNotions_LemmaBAlt_Tev_gen
-- name    : Formalism.MainNotions.LemmaBAlt.Tev_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:17:27.580897+00:00
-- url     : https://prove2.me/theorems/d4137c96-2ae4-532f-ad54-9648e49c876d
-- title:
--   Lemma BAlt: Tev gen
-- statement:
--   The Lemma BAlt construction uses the Tev gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSum.lean#L312-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSum.lean#L312-L331

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {F : Type*} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (e : Fin m → Fin k) (dcd : Fin k → Option (Fin m))

theorem Formalism.MainNotions.LemmaBAlt.Tev_gen (hd1 : ∀ a, dcd (e a) = some a) (hd2 : ∀ c a, dcd c = some a → c = e a) (S : Set (Fin N))
    (y : Fin N × Fin k → F) (a b : Fin m) (v : Fin N × Fin k) :
    Tev dcd y (glOpsE F LL S e a b (X v)) = glOpsE F LL S (id : Fin m → Fin m) a b (Tev dcd y (X v)) := by sorry
