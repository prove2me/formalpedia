-- Prove2me | Theorems.hex_bc.hex_2d.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_stabAutConj_holds
-- name    : Formalism.L2.SG.Pf.RelativeIndexFlags.stabAutConj_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:50:46.021397+00:00
-- url     : https://prove2.me/theorems/bc2d1df8-dfe0-573e-bf96-d9f0e8cac4b3
-- title:
--   Relative Index Flags: stab Aut Conj holds
-- statement:
--   The Relative Index Flags construction uses the stab Aut Conj holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/StabAutConjHolds.lean#L15-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/StabAutConjHolds.lean#L15-L78

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_4f.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_LoUniConjTranspose
import Definitions.hex_9f.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_StabAutConjHolds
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.RelativeIndexFlags.stabAutConj_holds (D : D7) (u u' : D.what₂.Word)
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
    (hE : TermEqIff D u u') (hrows : IsRowReps D F0 what₂) : StabAutConjP D u u' F0 what₂ := by sorry
