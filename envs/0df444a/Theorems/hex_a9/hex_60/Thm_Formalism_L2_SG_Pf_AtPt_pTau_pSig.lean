-- Prove2me | Theorems.hex_a9.hex_60.Thm_Formalism_L2_SG_Pf_AtPt_pTau_pSig
-- name    : Formalism.L2.SG.Pf.AtPt.pTau_pSig
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:58:03.58041+00:00
-- url     : https://prove2.me/theorems/a9605c82-a451-5af1-8644-127a7e34a121
-- title:
--   At Pt: p Tau p Sig
-- statement:
--   The At Pt construction uses the p Tau p Sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L46-L53

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups

theorem Formalism.L2.SG.Pf.AtPt.pTau_pSig {K : Type*} [Zero K] (bs : List (K × ℕ)) (i : ℕ) : pTau bs (pSig bs i) = pTau bs i := by sorry
