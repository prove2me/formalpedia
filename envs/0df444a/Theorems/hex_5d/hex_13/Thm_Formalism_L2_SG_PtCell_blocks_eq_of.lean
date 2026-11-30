-- Prove2me | Theorems.hex_5d.hex_13.Thm_Formalism_L2_SG_PtCell_blocks_eq_of
-- name    : Formalism.L2.SG.PtCell.blocks_eq_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:55:29.295044+00:00
-- url     : https://prove2.me/theorems/5d1320ba-8516-4222-abe5-3be0c9428bea
-- title:
--   Pt Cell: blocks eq of
-- statement:
--   The Pt Cell construction uses the blocks eq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PtCellUniq.lean#L234-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PtCellUniq.lean#L234-L273

import Mathlib
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_f4.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpUMul
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PtCell
open Matrix
variable {K : Type*} [Field K] {N : ℕ}
open Formalism.MainNotions.S

theorem Formalism.L2.SG.PtCell.blocks_eq_of (bs : List (K × ℕ)) (cs : List (K × ℕ)) (hb : ∀ b ∈ bs, 1 ≤ b.2) (hc : ∀ c ∈ cs, 1 ≤ c.2)
    (hsum : (bs.map Prod.snd).sum = (cs.map Prod.snd).sum)
    (hp : ∀ i < (bs.map Prod.snd).sum, pperm bs i = pperm cs i)
    (hv : ∀ i < (bs.map Prod.snd).sum, pval bs i = pval cs i) : bs = cs := by sorry
