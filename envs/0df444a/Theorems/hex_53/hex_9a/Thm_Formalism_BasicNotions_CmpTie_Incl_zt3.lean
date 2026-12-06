-- Prove2me | Theorems.hex_53.hex_9a.Thm_Formalism_BasicNotions_CmpTie_Incl_zt3
-- name    : Formalism.BasicNotions.CmpTie.Incl.zt3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:47:59.246131+00:00
-- url     : https://prove2.me/theorems/539aa428-68ad-5a2f-a9c3-b24846ed456f
-- title:
--   Incl: zt3
-- statement:
--   The Incl construction uses the zt3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/Zt3.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/Zt3.lean#L7-L10

import Definitions.hex_9b.hex_0b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LeafDefs
import Definitions.hex_12.hex_aa.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_Zt3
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
open GroundTheory.PAdicHodge
variable (l : ℕ) [Fact l.Prime]
set_option maxHeartbeats 200000

theorem Formalism.BasicNotions.CmpTie.Incl.zt3 (a : Reformulated.AutPerF.AcrisZero l (Cmp6.OC l)) :
    ((Reformulated.AutPerF.AcrisZero.map l (Cmp6.e l).toRingHom a : Reformulated.AutPerF.AcrisZero l (NC l)) : Reformulated.AutPerF.AinfInv l (NC l)) =
      Reformulated.AutPerF.AinfInv.map l (Cmp6.e l).toRingHom (a : Reformulated.AutPerF.AinfInv l (Cmp6.OC l)) := by sorry
