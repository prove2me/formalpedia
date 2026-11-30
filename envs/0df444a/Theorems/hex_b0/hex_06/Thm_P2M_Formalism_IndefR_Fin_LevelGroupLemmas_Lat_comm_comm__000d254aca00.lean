-- Prove2me | Theorems.hex_b0.hex_06.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_comm_comm__000d254aca00
-- name    : P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_comm_comm__000d254aca00
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:57:37.396577+00:00
-- url     : https://prove2.me/theorems/b006f13f-4fcb-597d-a59b-f684594462f2
-- title:
--   P2 M Formalism Indef R Fin Level Group Lemmas Lat comm comm  000d254aca00: P2 M Formalism Indef R Fin Level Group Lemmas Lat comm comm  000d254aca00
-- statement:
--   The P2 M Formalism Indef R Fin Level Group Lemmas Lat comm comm  000d254aca00 construction uses the P2 M Formalism Indef R Fin Level Group Lemmas Lat comm comm  000d254aca00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/InfPartOfSplitIdem.lean#L910-L915
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/InfPartOfSplitIdem.lean#L910-L915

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

theorem P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_comm_comm__000d254aca00 (y : Af D.host.F ⊗[D.host.F] D.host.E) :
    Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F) (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E y) = y := by sorry

alias «Formalism».«IndefR».«Fin».«LevelGroupLemmas».«Lat».«comm_comm'» := P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_comm_comm__000d254aca00
