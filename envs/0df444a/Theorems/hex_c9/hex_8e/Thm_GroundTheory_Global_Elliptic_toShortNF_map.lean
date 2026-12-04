-- Prove2me | Theorems.hex_c9.hex_8e.Thm_GroundTheory_Global_Elliptic_toShortNF_map
-- name    : GroundTheory.Global.Elliptic.toShortNF_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:47:37.145747+00:00
-- url     : https://prove2.me/theorems/c98e613c-3ea0-511c-a507-2cd00838ec52
-- title:
--   Elliptic: to Short NF map
-- statement:
--   The Elliptic construction uses the to Short NF map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremModels.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremModels.lean#L39-L43

import Mathlib
import Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
import Definitions.hex_aa.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
variable {F F' : Type*} [Field F] [Field F']

theorem GroundTheory.Global.Elliptic.toShortNF_map (W : WeierstrassCurve F) [Invertible (2 : F)] [Invertible (3 : F)]
    [Invertible (2 : F')] [Invertible (3 : F')] (f : F →+* F') :
    W.toShortNF.map f = (W.map f).toShortNF := by sorry
