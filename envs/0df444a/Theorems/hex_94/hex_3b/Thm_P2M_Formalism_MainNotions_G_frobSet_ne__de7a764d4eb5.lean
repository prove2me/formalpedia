-- Prove2me | Theorems.hex_94.hex_3b.Thm_P2M_Formalism_MainNotions_G_frobSet_ne__de7a764d4eb5
-- name    : P2M_Formalism_MainNotions_G_frobSet_ne__de7a764d4eb5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:44:56.357555+00:00
-- url     : https://prove2.me/theorems/943b0ff5-5ffa-45fb-94cf-d3831601414e
-- title:
--   P2 M Formalism Main Notions G frob Set ne  de7a764d4eb5: P2 M Formalism Main Notions G frob Set ne  de7a764d4eb5
-- statement:
--   The P2 M Formalism Main Notions G frob Set ne  de7a764d4eb5 construction uses the P2 M Formalism Main Notions G frob Set ne  de7a764d4eb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/NotIsCsOfGIdx.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/NotIsCsOfGIdx.lean#L9-L18

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_63.hex_56.Def_Development_AutomorphicArithmetic_OrbitLabellings_NotIsCsOfGIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G

theorem P2M_Formalism_MainNotions_G_frobSet_ne__de7a764d4eb5 (D : D7) {p : ℕ} (hp : p.Prime) : ∃ g, g ∈ frobSet D p := by sorry

alias «Formalism».«MainNotions».«G».«frobSet_ne'» := P2M_Formalism_MainNotions_G_frobSet_ne__de7a764d4eb5
