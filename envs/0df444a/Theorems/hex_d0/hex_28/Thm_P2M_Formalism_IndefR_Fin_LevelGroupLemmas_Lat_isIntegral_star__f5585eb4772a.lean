-- Prove2me | Theorems.hex_d0.hex_28.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntegral_star__f5585eb4772a
-- name    : P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntegral_star__f5585eb4772a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:47:19.265137+00:00
-- url     : https://prove2.me/theorems/d0288263-5686-548c-b9ac-326f0fb41fd8
-- title:
--   P2 M Formalism Indef R Fin Level Group Lemmas Lat is Integral star  f5585eb4772a: P2 M Formalism Indef R Fin Level Group Lemmas Lat is Integral star  f5585eb4772a
-- statement:
--   The P2 M Formalism Indef R Fin Level Group Lemmas Lat is Integral star  f5585eb4772a construction uses the P2 M Formalism Indef R Fin Level Group Lemmas Lat is Integral star  f5585eb4772a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/InfPartOfSplitIdem.lean#L505-L506
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/InfPartOfSplitIdem.lean#L505-L506

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
variable {S T ΛS ΛT}

theorem P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntegral_star__f5585eb4772a (x : 𝓞 D.host.E) : IsIntegral ℤ (star (x : D.host.E)) := by sorry

alias «Formalism».«IndefR».«Fin».«LevelGroupLemmas».«Lat».«isIntegral_star'» := P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntegral_star__f5585eb4772a
