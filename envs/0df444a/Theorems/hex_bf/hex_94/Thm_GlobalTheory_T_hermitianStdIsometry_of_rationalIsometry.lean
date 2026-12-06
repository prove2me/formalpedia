-- Prove2me | Theorems.hex_bf.hex_94.Thm_GlobalTheory_T_hermitianStdIsometry_of_rationalIsometry
-- name    : GlobalTheory.T.hermitianStdIsometry_of_rationalIsometry
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:33:48.543386+00:00
-- url     : https://prove2.me/theorems/bf94730f-26fc-54d8-b6bc-4dc84fe6785b
-- title:
--   T: hermitian Std Isometry of rational Isometry
-- statement:
--   The T construction uses the hermitian Std Isometry of rational Isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianStdIsometryOfRationalIsometryStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianStdIsometryOfRationalIsometryStatement.lean#L9-L10

import Mathlib
import Definitions.hex_45.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianStdIsometryOfRationalIsometry
import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_c8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianStdIsometryOfRationalIsometryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitianStdIsometry_of_rationalIsometry : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents.RationalSt D → GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents.StdIsomSt D := by sorry
