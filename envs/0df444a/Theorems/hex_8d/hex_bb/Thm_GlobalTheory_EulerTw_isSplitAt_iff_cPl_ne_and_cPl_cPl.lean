-- Prove2me | Theorems.hex_8d.hex_bb.Thm_GlobalTheory_EulerTw_isSplitAt_iff_cPl_ne_and_cPl_cPl
-- name    : GlobalTheory.EulerTw.isSplitAt_iff_cPl_ne_and_cPl_cPl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:54:13.573482+00:00
-- url     : https://prove2.me/theorems/8dbb242f-ab95-5541-9c40-c2b2e40dcb67
-- title:
--   Euler Tw: is Split At iff c Pl ne and c Pl c Pl
-- statement:
--   The Euler Tw construction uses the is Split At iff c Pl ne and c Pl c Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSplitAtIffCPlNeAndCPlCPl.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSplitAtIffCPlNeAndCPlCPl.lean#L9-L15

import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_0d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointEqOfSectionComponentsEq
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitAtIffCPlNeAndCPlCPl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.EulerTw

theorem GlobalTheory.EulerTw.isSplitAt_iff_cPl_ne_and_cPl_cPl :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E),
      (IsSplitAt w ↔ GlobalTheory.EulerTw.cPl E w ≠ w) ∧ GlobalTheory.EulerTw.cPl E (GlobalTheory.EulerTw.cPl E w) = w := by sorry
