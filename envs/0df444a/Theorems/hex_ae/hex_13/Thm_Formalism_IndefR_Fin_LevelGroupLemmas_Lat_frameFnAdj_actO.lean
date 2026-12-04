-- Prove2me | Theorems.hex_ae.hex_13.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_frameFnAdj_actO
-- name    : Formalism.IndefR.Fin.LevelGroupLemmas.Lat.frameFnAdj_actO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:34:35.957245+00:00
-- url     : https://prove2.me/theorems/ae13158f-cfbc-5114-b0df-74f2173ee44c
-- title:
--   Lat: frame Fn Adj act O
-- statement:
--   The Lat construction uses the frame Fn Adj act O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/InfPartOfSplitIdem.lean#L1350-L1372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/InfPartOfSplitIdem.lean#L1350-L1372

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
set_option maxHeartbeats 2000000

theorem Formalism.IndefR.Fin.LevelGroupLemmas.Lat.frameFnAdj_actO {βS : GL (Fin S.rank) (EAf D)} {βT : GL (Fin T.rank) (EAf D)} (e : AE D)
    (G : (∀ PP : Formalism.L2.DIV.Pl D.host.E, Matrix (Fin S.rank) (Fin T.rank) (Formalism.L2.DIV.kP PP)) → ℂ)
    {g : GA D S} {h : GA D T} {yg : GL (Fin S.rank) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)}
    {yh : GL (Fin T.rank) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)}
    (hyg : frG S βS g = Formalism.L2.DIV.intGL D.host.F D.host.E S.rank yg)
    (hyh : frG T βT h = Formalism.L2.DIV.intGL D.host.F D.host.E T.rank yh) (x : WO S T) :
    frameFnAdj S T βS βT e G (actO S T g h x) =
      frameFnAdj S T βS βT e (fun U => G (fun PP =>
        (yg : Matrix (Fin S.rank) (Fin S.rank) _).map (Formalism.L2.DIV.resS D.host.F PP) * U PP *
          ((yh⁻¹ : GL (Fin T.rank) _) : Matrix (Fin T.rank) (Fin T.rank) _).map (Formalism.L2.DIV.resS D.host.F PP))) x := by sorry
