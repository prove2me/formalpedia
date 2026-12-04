-- Prove2me | Theorems.hex_79.hex_b8.Thm_Formalism_L2_SG_Pf_IndexCocycleOrbits_CU_ptEntry_uniq
-- name    : Formalism.L2.SG.Pf.IndexCocycleOrbits.CU.ptEntry_uniq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:18:59.994273+00:00
-- url     : https://prove2.me/theorems/79b8f459-def9-555d-9930-028a173bd539
-- title:
--   CU: pt Entry uniq
-- statement:
--   The CU construction uses the pt Entry uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IndexCocycleOrbits/PtEntryExists.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IndexCocycleOrbits/PtEntryExists.lean#L26-L32

import Mathlib
import Definitions.hex_38.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_OrbStabZ
import Definitions.hex_c4.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_PtEntryExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IndexCocycleOrbits Formalism.L2.SG.Pf.IndexCocycleOrbits.CU
open Formalism.MainNotions.S Matrix

theorem Formalism.L2.SG.Pf.IndexCocycleOrbits.CU.ptEntry_uniq {K : Type*} [Zero K] :
    ∀ (bs : List (K × ℕ)) (i j j' : ℕ), ptEntry bs i j ≠ 0 → ptEntry bs i j' ≠ 0 → j = j'
  := by sorry
