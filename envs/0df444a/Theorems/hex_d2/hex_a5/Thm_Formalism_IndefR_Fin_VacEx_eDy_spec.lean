-- Prove2me | Theorems.hex_d2.hex_a5.Thm_Formalism_IndefR_Fin_VacEx_eDy_spec
-- name    : Formalism.IndefR.Fin.VacEx.eDy_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:13:19.78799+00:00
-- url     : https://prove2.me/theorems/d2a561aa-b128-5336-b24f-1bcaf304f6ca
-- title:
--   Vac Ex: e Dy spec
-- statement:
--   The Vac Ex construction uses the e Dy spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExA.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExA.lean#L31-L35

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

theorem Formalism.IndefR.Fin.VacEx.eDy_spec (hdy : DyadIdem D) (v : HeightOneSpectrum (𝓞 D.host.F)) (h2 : (2 : 𝓞 D.host.F) ∈ v.asIdeal) :
    IsDyIdem v (eDy (D := D) v) := by sorry
