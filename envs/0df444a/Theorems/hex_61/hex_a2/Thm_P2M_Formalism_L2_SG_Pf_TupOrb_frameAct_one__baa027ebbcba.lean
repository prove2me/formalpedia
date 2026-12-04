-- Prove2me | Theorems.hex_61.hex_a2.Thm_P2M_Formalism_L2_SG_Pf_TupOrb_frameAct_one__baa027ebbcba
-- name    : P2M_Formalism_L2_SG_Pf_TupOrb_frameAct_one__baa027ebbcba
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:11:23.862999+00:00
-- url     : https://prove2.me/theorems/61a247f9-69ec-5dc3-93b7-0019500296f8
-- title:
--   P2 M Formalism L2 SG Pf Tup Orb frame Act one  baa027ebbcba: P2 M Formalism L2 SG Pf Tup Orb frame Act one  baa027ebbcba
-- statement:
--   The P2 M Formalism L2 SG Pf Tup Orb frame Act one  baa027ebbcba construction uses the P2 M Formalism L2 SG Pf Tup Orb frame Act one  baa027ebbcba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOrb.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOrb.lean#L48-L50

import Mathlib
import Definitions.hex_71.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RepAtTup
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOrb
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem P2M_Formalism_L2_SG_Pf_TupOrb_frameAct_one__baa027ebbcba {n : ℕ} (f : Fin n → S.V) (b : Fin n) :
    frameAct f (1 : Matrix (Fin n) (Fin n) (𝓞 E)) b = f b := by sorry

alias «Formalism».«L2».«SG».«Pf».«TupOrb».«frameAct_one'» := P2M_Formalism_L2_SG_Pf_TupOrb_frameAct_one__baa027ebbcba
