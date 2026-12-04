-- Prove2me | Theorems.hex_a3.hex_47.Thm_Formalism_IndefR_Fin_VacEx_phase_expand
-- name    : Formalism.IndefR.Fin.VacEx.phase_expand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:19:49.921241+00:00
-- url     : https://prove2.me/theorems/a34772df-d20d-5c0c-b923-ec41c6e1c7f0
-- title:
--   Vac Ex: phase expand
-- statement:
--   The Vac Ex construction uses the phase expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExA.lean#L333-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExA.lean#L333-L343

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)
variable {S T}

theorem Formalism.IndefR.Fin.VacEx.phase_expand (hdy : DyadIdem D) (x r z : WO S T) (hr : ∀ i j, finPart D (r i j) = 0)
    (hx : ∀ i j, infPart D (x i j) = 0) (hz : ∀ i j, infPart D (z i j) = 0) :
    symplOH S T (r + x) z + symplOH S T (e2 D • (r + x + z)) (r + x + z) =
      symplOH S T (e2 D • (r + x)) (r + x) +
        (symplOH S T x z + symplOH S T (e2 D • x) z + symplOH S T (e2 D • z) x + symplOH S T (e2 D • z) z) := by sorry
