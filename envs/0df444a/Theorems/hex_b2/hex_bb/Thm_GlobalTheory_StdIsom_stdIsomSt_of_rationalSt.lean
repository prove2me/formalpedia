-- Prove2me | Theorems.hex_b2.hex_bb.Thm_GlobalTheory_StdIsom_stdIsomSt_of_rationalSt
-- name    : GlobalTheory.StdIsom.stdIsomSt_of_rationalSt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:21:57.416329+00:00
-- url     : https://prove2.me/theorems/b2bb81d2-7a34-5560-a8eb-9770460232fd
-- title:
--   Std Isom: std Isom St of rational St
-- statement:
--   The Std Isom construction uses the std Isom St of rational St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianStdIsometryOfRationalIsometry.lean#L132-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianStdIsometryOfRationalIsometry.lean#L132-L144

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_45.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianStdIsometryOfRationalIsometry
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
noncomputable section
open GlobalTheory GlobalTheory.StdIsom
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
variable {D : D7}

theorem GlobalTheory.StdIsom.stdIsomSt_of_rationalSt : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents.RationalSt D → GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents.StdIsomSt D := by sorry
