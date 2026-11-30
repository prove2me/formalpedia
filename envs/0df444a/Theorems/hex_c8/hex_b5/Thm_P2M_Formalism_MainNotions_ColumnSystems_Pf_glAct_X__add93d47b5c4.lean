-- Prove2me | Theorems.hex_c8.hex_b5.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_glAct_X__add93d47b5c4
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_glAct_X__add93d47b5c4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:46:42.867965+00:00
-- url     : https://prove2.me/theorems/c8b58f45-f3b0-511d-9a95-8fba6fd94c3c
-- title:
--   P2 M Formalism Main Notions Column Systems Pf gl Act X  add93d47b5c4: P2 M Formalism Main Notions Column Systems Pf gl Act X  add93d47b5c4
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf gl Act X  add93d47b5c4 construction uses the P2 M Formalism Main Notions Column Systems Pf gl Act X  add93d47b5c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L32-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L32-L66

import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.PolBridge
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]
open Classical

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_glAct_X__add93d47b5c4 (Lt : Letters (Fin N)) (S : Set (Fin N)) (c d : Fin r) (a : Fin N) (e : Fin r) :
    glAct K Lt S c d (X (a, e)) =
      if a ∈ S then (if Lt.vec a = true then (if e = d then X (a, c) else 0) else (if e = c then -X (a, d) else 0))
      else 0 := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«glAct_X'» := P2M_Formalism_MainNotions_ColumnSystems_Pf_glAct_X__add93d47b5c4
