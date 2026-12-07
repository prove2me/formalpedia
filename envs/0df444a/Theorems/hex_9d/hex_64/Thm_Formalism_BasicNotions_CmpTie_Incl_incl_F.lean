-- Prove2me | Theorems.hex_9d.hex_64.Thm_Formalism_BasicNotions_CmpTie_Incl_incl_F
-- name    : Formalism.BasicNotions.CmpTie.Incl.incl_F
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:51:09.973482+00:00
-- url     : https://prove2.me/theorems/9d64f53a-da3a-5293-bf23-3d467cf06e40
-- title:
--   Incl: incl F
-- statement:
--   The Incl construction uses the incl F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/InclDone.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/InclDone.lean#L10-L12

import Definitions.hex_d6.hex_21.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_InclAsm
import Definitions.hex_f5.hex_b1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LeafMain
import Definitions.hex_48.hex_32.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_InclDone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
variable (l : ℕ) [Fact l.Prime]

theorem Formalism.BasicNotions.CmpTie.Incl.incl_F (f : Reformulated.AutPerF.Bcris l (Cmp6.OC l) →+* Reformulated.AutPerF.BdR l (Cmp6.OC l)) :
    IsCrisDRF f ↔ Formalism.Per6.IsCrisDR l (((Cmp6.cD l).toRingHom.comp f).comp (Cmp6.cBc l).symm.toRingHom) := by sorry
