-- Prove2me | Theorems.hex_85.hex_e1.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_Filt_cj_subgroupOf
-- name    : Formalism.L2.SG.Pf.RelativeIndexFlags.Filt.cj_subgroupOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T08:56:01.665495+00:00
-- url     : https://prove2.me/theorems/85e126dc-330d-4e39-9e11-9f37cd1a41d7
-- title:
--   Filt: cj subgroup Of
-- statement:
--   The Filt construction uses the cj subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/RelIndexUnipotentConjSymm.lean#L33-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/RelIndexUnipotentConjSymm.lean#L33-L46

import Mathlib
import Definitions.hex_df.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_InvSubOneBd
import Definitions.hex_f2.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_FiltRelIndex
import Definitions.hex_40.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_RelIndexUnipotentConjSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags Formalism.L2.SG.Pf.RelativeIndexFlags.Filt
variable {n : ℕ} {K : Type*} [Field K] (L : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))

theorem Formalism.L2.SG.Pf.RelativeIndexFlags.Filt.cj_subgroupOf (X : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hg : g ∈ L) (hX : X ≤ L) :
    (cj g X).subgroupOf L = cj ⟨g, hg⟩ (X.subgroupOf L) := by sorry
