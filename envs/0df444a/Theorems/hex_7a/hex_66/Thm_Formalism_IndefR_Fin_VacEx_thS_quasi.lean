-- Prove2me | Theorems.hex_7a.hex_66.Thm_Formalism_IndefR_Fin_VacEx_thS_quasi
-- name    : Formalism.IndefR.Fin.VacEx.thS_quasi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:22.515423+00:00
-- url     : https://prove2.me/theorems/7a6686a6-f87c-57b0-bf0d-eb09d6e76544
-- title:
--   Vac Ex: th S quasi
-- statement:
--   The Vac Ex construction uses the th S quasi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExA.lean#L287-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExA.lean#L287-L308

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.IndefR.Fin.VacEx.thS_quasi (ψ : AddChar (AF D.host.F) ℂ) (hψF : ∀ a : D.host.F, ψ (algebraMap D.host.F (AF D.host.F) a) = 1)
    (Φ : WO S T → ℂ) (γ₀ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (w : WO S T) :
    thS S T ψ Φ (ratW T S γ₀ + w) = ψ (-(symplOH S T (ratW T S γ₀) w)) * thS S T ψ Φ w := by sorry
