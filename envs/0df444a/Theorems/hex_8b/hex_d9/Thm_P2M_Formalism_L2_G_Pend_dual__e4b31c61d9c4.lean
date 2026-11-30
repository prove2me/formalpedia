-- Prove2me | Theorems.hex_8b.hex_d9.Thm_P2M_Formalism_L2_G_Pend_dual__e4b31c61d9c4
-- name    : P2M_Formalism_L2_G_Pend_dual__e4b31c61d9c4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:57:40.761081+00:00
-- url     : https://prove2.me/theorems/8bd9825c-cfde-569d-afc0-518e342344cb
-- title:
--   P2 M Formalism L2 G Pend dual  e4b31c61d9c4: P2 M Formalism L2 G Pend dual  e4b31c61d9c4
-- statement:
--   The P2 M Formalism L2 G Pend dual  e4b31c61d9c4 construction uses the P2 M Formalism L2 G Pend dual  e4b31c61d9c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SubstZOfXCoordZA.lean#L134-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SubstZOfXCoordZA.lean#L134-L147

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open scoped Kronecker Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
variable {X} {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j La La')
variable {n' : ℕ} (B : OmBasis p n')

theorem P2M_Formalism_L2_G_Pend_dual__e4b31c61d9c4 (i i' : Fin (n' / 2)) :
    ∑ r, (sigW p)^[2 * i.val] (B.omS r) * (sigW p)^[2 * i'.val] (B.om r) = if i = i' then 1 else 0 := by sorry

alias «Formalism».«L2».«G».«Pend».«dual'» := P2M_Formalism_L2_G_Pend_dual__e4b31c61d9c4
