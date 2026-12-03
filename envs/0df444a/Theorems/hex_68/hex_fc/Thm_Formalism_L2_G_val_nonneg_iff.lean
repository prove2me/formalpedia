-- Prove2me | Theorems.hex_68.hex_fc.Thm_Formalism_L2_G_val_nonneg_iff
-- name    : Formalism.L2.G.val_nonneg_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:36:29.138454+00:00
-- url     : https://prove2.me/theorems/68fc62f1-3856-5fa8-8d59-0067133a3ac7
-- title:
--   G: val nonneg iff
-- statement:
--   The G construction uses the val nonneg iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ExtWRec.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ExtWRec.lean#L12-L20

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b2.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWEx
import Definitions.hex_fc.hex_f2.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7)

theorem Formalism.L2.G.val_nonneg_iff (w : D.what₂.places.Pl) (x : D.what₂.LL) :
    (0 : WithTop ℤ) ≤ D.what₂.places.val w x ↔ (D.plEq w).valuation D.what₂.LL x ≤ 1 := by sorry
