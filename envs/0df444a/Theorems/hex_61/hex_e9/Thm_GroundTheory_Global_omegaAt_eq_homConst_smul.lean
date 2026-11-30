-- Prove2me | Theorems.hex_61.hex_e9.Thm_GroundTheory_Global_omegaAt_eq_homConst_smul
-- name    : GroundTheory.Global.omegaAt_eq_homConst_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:41:26.815132+00:00
-- url     : https://prove2.me/theorems/61e92db4-0f1c-5162-a448-21c46a1c173a
-- title:
--   Global: omega At eq hom Const smul
-- statement:
--   The Global construction uses the omega At eq hom Const smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialConstant.lean#L135-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialConstant.lean#L135-L137

import Mathlib
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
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
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Global.omegaAt_eq_homConst_smul (Q : isogHom E E') :
    omegaAt E' Q.1 = homConst E E' Q • invariantDifferential E := by sorry
