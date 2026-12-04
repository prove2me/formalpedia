-- Prove2me | Theorems.hex_90.hex_62.Thm_Formalism_L2_SG_Pf_SatGramRep_mem_fam_iff
-- name    : Formalism.L2.SG.Pf.SatGramRep.mem_fam_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:17:19.767899+00:00
-- url     : https://prove2.me/theorems/9062ef57-5cc0-5fd8-bf33-1bb7a25f4646
-- title:
--   Sat Gram Rep: mem fam iff
-- statement:
--   The Sat Gram Rep construction uses the mem fam iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActRRep.lean#L37-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActRRep.lean#L37-L55

import Mathlib
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_5b.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActRRep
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
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}

theorem Formalism.L2.SG.Pf.SatGramRep.mem_fam_iff (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
    {t s : GTerm X u u' F0 F0' what₂ rows'} (h : t.toTerm = s.toTerm)
    (S : Set (GTerm X u u' F0 F0' what₂ rows'))
    (hS : S ∈ ({(tOf F0 F0' TR cs cs' FdN FdN').genSet, (tOf F0 F0' TR cs cs' FdN FdN').ngSet,
      (tOf F0 F0' TR cs cs' FdN FdN').degSet} : Set (Set (GTerm X u u' F0 F0' what₂ rows')))) :
    t ∈ S ↔ s ∈ S := by sorry
