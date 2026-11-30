-- Prove2me | Theorems.hex_5c.hex_85.Thm_Formalism_G0_TypeIIDownP_countBelow_eq
-- name    : Formalism.G0.TypeIIDownP.countBelow_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:12:06.765857+00:00
-- url     : https://prove2.me/theorems/5c85eb5a-11fa-45d2-9e5e-f8bc4713383e
-- title:
--   Type IIDown P: count Below eq
-- statement:
--   The Type IIDown P construction uses the count Below eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/TypeIIDown.lean#L138-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/TypeIIDown.lean#L138-L154

import Definitions.hex_f6.hex_6a.Def_Formalism_SubspaceCounting_StatementB
import Definitions.hex_fc.hex_a3.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_QVandermonde
import Definitions.hex_7c.hex_3d.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_SubspaceCount
import Definitions.hex_48.hex_29.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TypeIIDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.G0
open Formalism.G0.TypeIIDownP
open QVandermondeP

theorem Formalism.G0.TypeIIDownP.countBelow_eq {F W : Type} [Field F] [AddCommGroup W] [Module F W] [Finite W]
    (A : Submodule F W) (k : ℕ) :
    countBelow A k = countBelow (⊤ : Submodule F A) k := by sorry
