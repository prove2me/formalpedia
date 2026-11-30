-- Prove2me | Theorems.hex_c8.hex_18.Thm_GroundTheory_Global_ffCongr_aeval
-- name    : GroundTheory.Global.ffCongr_aeval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:38:13.046535+00:00
-- url     : https://prove2.me/theorems/c8186de2-a2bf-5138-b2af-db936c921e22
-- title:
--   Global: ff Congr aeval
-- statement:
--   The Global construction uses the ff Congr aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeField.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeField.lean#L38-L41

import Mathlib
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u

theorem GroundTheory.Global.ffCongr_aeval {K : Type u} [Field K] {C D : WeierstrassCurve K} (h : C = D) (p : K[X]) :
    ffCongr h (aeval (genX C) p) = aeval (genX D) p := by sorry
