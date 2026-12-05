-- Prove2me | Theorems.hex_61.hex_72.Thm_P2M_Formalism_IndefR_Fin_VacEx_AF_ext__67293c95d818
-- name    : P2M_Formalism_IndefR_Fin_VacEx_AF_ext__67293c95d818
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:44.56063+00:00
-- url     : https://prove2.me/theorems/61726e46-0cf3-52a5-9a16-f3aecf3687bb
-- title:
--   P2 M Formalism Indef R Fin Vac Ex AF ext  67293c95d818: P2 M Formalism Indef R Fin Vac Ex AF ext  67293c95d818
-- statement:
--   The P2 M Formalism Indef R Fin Vac Ex AF ext  67293c95d818 construction uses the P2 M Formalism Indef R Fin Vac Ex AF ext  67293c95d818 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExApp.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExApp.lean#L22-L24

import Definitions.hex_96.hex_b4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FDMSubCompact
import Definitions.hex_28.hex_5f.Def_ReciprocityTheory_AdeleApproximation_AdeleIntA
import Definitions.hex_13.hex_a0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExApp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Formalism.IndefR.PHeisFC Formalism.IndefR.Eqv
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_IndefR_Fin_VacEx_AF_ext__67293c95d818 {p q : AF D.host.F} (h1 : fstA D.host.F p = fstA D.host.F q) (h2 : sndA D.host.F p = sndA D.host.F q) :
    p = q := by sorry

alias «Formalism».«IndefR».«Fin».«VacEx».«AF_ext'» := P2M_Formalism_IndefR_Fin_VacEx_AF_ext__67293c95d818
