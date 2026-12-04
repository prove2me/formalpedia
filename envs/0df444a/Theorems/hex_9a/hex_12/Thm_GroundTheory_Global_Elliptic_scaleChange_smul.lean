-- Prove2me | Theorems.hex_9a.hex_12.Thm_GroundTheory_Global_Elliptic_scaleChange_smul
-- name    : GroundTheory.Global.Elliptic.scaleChange_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:01:28.373496+00:00
-- url     : https://prove2.me/theorems/9a121fe9-110c-5f56-aace-4de06d2c831c
-- title:
--   Elliptic: scale Change smul
-- statement:
--   The Elliptic construction uses the scale Change smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFrobenius.lean#L63-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFrobenius.lean#L63-L73

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_24.hex_e1.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
import Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
import Definitions.hex_35.hex_a2.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremPointHom
import Definitions.hex_b0.hex_d8.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremReduction
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Definitions.hex_d3.hex_fe.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFrobenius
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
open NumberField Module IsDedekindDomain IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
  GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
universe u
variable {k : Type u} [Field k] [DecidableEq k] [PerfectField k] (Ω : Type u) [Field Ω]
  [Algebra k Ω] [IsAlgClosed Ω] [DecidableEq Ω]
omit [DecidableEq k] [PerfectField k]

theorem GroundTheory.Global.Elliptic.scaleChange_smul {T : WeierstrassCurve k} (hT : IsShortForm T) (u : kˣ)
    (h4 : T.a₄ = (u : k) ^ 4 * T.a₄) (h6 : T.a₆ = (u : k) ^ 6 * T.a₆) :
    scaleChange u • T = T := by sorry
