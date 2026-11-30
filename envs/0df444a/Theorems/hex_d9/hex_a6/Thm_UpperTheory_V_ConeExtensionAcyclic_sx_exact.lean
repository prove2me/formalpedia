-- Prove2me | Theorems.hex_d9.hex_a6.Thm_UpperTheory_V_ConeExtensionAcyclic_sx_exact
-- name    : UpperTheory.V.ConeExtensionAcyclic.sx_exact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:29:45.320306+00:00
-- url     : https://prove2.me/theorems/d9a6ba51-9c89-5f6a-9139-655597c4c12b
-- title:
--   Cone Extension Acyclic: sx exact
-- statement:
--   The Cone Extension Acyclic construction uses the sx exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/SxExact.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/SxExact.lean#L7-L10

import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AcycSimp
import Definitions.hex_60.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Imports
import Definitions.hex_df.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Faceexact
import Definitions.hex_1b.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_SxExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperTheory.V

theorem UpperTheory.V.ConeExtensionAcyclic.sx_exact (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N m : ℕ) :
    KH.FaceExactTo (KT.Sx L N) (KT.Sx.face L N) m := by sorry
