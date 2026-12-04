-- Prove2me | Theorems.hex_b0.hex_69.Thm_GlobalTheory_RationalIsometry_rationalSt
-- name    : GlobalTheory.RationalIsometry.rationalSt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:57:02.647404+00:00
-- url     : https://prove2.me/theorems/b0690824-34b5-551d-b0b9-796214cd5ecd
-- title:
--   Rational Isometry: rational St
-- statement:
--   The Rational Isometry construction uses the rational St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianSpacesIsometricOfRankSignature.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianSpacesIsometricOfRankSignature.lean#L70-L72

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_78.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianSpacesSameSignatureIsometric
import Definitions.hex_68.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianSpacesIsometricOfRankSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.RationalIsometry
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.LocalConjugacy

theorem GlobalTheory.RationalIsometry.rationalSt (D : D7) : GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents.RationalSt D := by sorry
