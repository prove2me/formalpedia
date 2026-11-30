-- Prove2me | Theorems.hex_4b.hex_9e.Thm_UpperTheory_V_ConeExtensionAcyclic_acyc_union
-- name    : UpperTheory.V.ConeExtensionAcyclic.acyc_union
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:19:10.205211+00:00
-- url     : https://prove2.me/theorems/4b9e0be1-4b8e-48f6-a219-f61303f64463
-- title:
--   Cone Extension Acyclic: acyc union
-- statement:
--   The Cone Extension Acyclic construction uses the acyc union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/AcycUnion.lean#L7-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/AcycUnion.lean#L7-L41

import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_45.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AltDoubleSum
import Definitions.hex_56.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_BdMem
import Definitions.hex_98.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AcycUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set UpperTheory.V.ConeExtensionAcyclic

theorem UpperTheory.V.ConeExtensionAcyclic.acyc_union :
    ∀ {I : Type} (A B : ∀ n, Set (Fin n → I)), FaceClosed A → FaceClosed B → Acyc A → Acyc B → Acyc (fun n => A n ∩ B n) → Acyc (fun n => A n ∪ B n) := by sorry
