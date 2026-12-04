-- Prove2me | Theorems.hex_66.hex_10.Thm_Formalism_L2_SG_Pf_IndexCocycleOrbits_CU_ptEntry_exists
-- name    : Formalism.L2.SG.Pf.IndexCocycleOrbits.CU.ptEntry_exists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:47:58.426574+00:00
-- url     : https://prove2.me/theorems/66106a75-1810-5158-b25a-0160918ec32a
-- title:
--   CU: pt Entry exists
-- statement:
--   The CU construction uses the pt Entry exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IndexCocycleOrbits/PtEntryExists.lean#L34-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IndexCocycleOrbits/PtEntryExists.lean#L34-L49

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

theorem Formalism.L2.SG.Pf.IndexCocycleOrbits.CU.ptEntry_exists {K : Type*} [Zero K] :
    ∀ (bs : List (K × ℕ)), (∀ b ∈ bs, b.1 ≠ 0) → ∀ i, i < (bs.map Prod.snd).sum → ∃ j, ptEntry bs i j ≠ 0
  := by sorry
