-- Prove2me | Theorems.hex_78.hex_08.Thm_GlobalTheory_T_rescaleDegDataTrivialisations_psiEven_of_sqrt
-- name    : GlobalTheory.T.rescaleDegDataTrivialisations_psiEven_of_sqrt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:23:32.372056+00:00
-- url     : https://prove2.me/theorems/7808dcda-1ad4-5abf-a944-e505dddefd15
-- title:
--   T: rescale Deg Data Trivialisations psi Even of sqrt
-- statement:
--   The T construction uses the rescale Deg Data Trivialisations psi Even of sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RescaleDegDataTrivialisationsPsiEvenOfSqrtStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RescaleDegDataTrivialisationsPsiEvenOfSqrtStatement.lean#L12-L13

import Mathlib
import Definitions.hex_c1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescaleDegDataTrivialisationsPsiEvenOfSqrt
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_95.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescaleDegDataTrivialisationsPsiEvenOfSqrtStatement
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rescaleDegDataTrivialisations_psiEven_of_sqrt : ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (h eta : D.X → (FractionRing R)ˣ), EvenDefect D h → (∀ a b, eta (a + b) = eta a * eta b) → (∀ a, eta a ^ 2 = h a) → (rescale D eta).PsiEven := by sorry
