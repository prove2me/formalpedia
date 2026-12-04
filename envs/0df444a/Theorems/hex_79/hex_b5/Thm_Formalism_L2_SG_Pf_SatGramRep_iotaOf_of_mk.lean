-- Prove2me | Theorems.hex_79.hex_b5.Thm_Formalism_L2_SG_Pf_SatGramRep_iotaOf_of_mk
-- name    : Formalism.L2.SG.Pf.SatGramRep.iotaOf_of_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:28:29.146239+00:00
-- url     : https://prove2.me/theorems/79b5fd6c-8111-5230-b3b4-187e3019bb0d
-- title:
--   Sat Gram Rep: iota Of of mk
-- statement:
--   The Sat Gram Rep construction uses the iota Of of mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActRRep.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActRRep.lean#L88-L92

import Mathlib
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_5b.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActRRep
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.NormCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramRep
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
  (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows')
variable {F0 F0' TR cs cs'}

theorem Formalism.L2.SG.Pf.SatGramRep.iotaOf_of_mk (hI : IotaRep F0 F0' TR cs cs') (t : GTerm X u u' F0 F0' what₂ rows')
    (p : GCar X u u' F0 F0' t.lam t.lam') (hp : t.cls = Quot.mk _ p) :
    iotaOf TR cs cs' t =
      levi TR (kOf X u u' (cs.h (cs.base t.lam) : X.B.I.Gf) (cs'.h (cs'.base t.lam') : X.B.I.Gf) p.1.1) := by sorry
