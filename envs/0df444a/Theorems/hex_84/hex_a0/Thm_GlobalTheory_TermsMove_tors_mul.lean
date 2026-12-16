-- Prove2me | Theorems.hex_84.hex_a0.Thm_GlobalTheory_TermsMove_tors_mul
-- name    : GlobalTheory.TermsMove.tors_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:35:50.177156+00:00
-- url     : https://prove2.me/theorems/84a0f153-5c14-5fb2-a456-e70e1d0f4346
-- title:
--   Terms Move: tors mul
-- statement:
--   The Terms Move construction uses the tors mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaWitnessesBaseChangeMember.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaWitnessesBaseChangeMember.lean#L19-L27

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_ba.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPull
import Definitions.hex_50.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullIso
import Definitions.hex_a5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaWitnessesBaseChangeMember
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep.BaseTerms
noncomputable section
open GlobalTheory GlobalTheory.TermsMove

theorem GlobalTheory.TermsMove.tors_mul {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
    {g : GtPtF D F} {n : ℕ} (d : ℕ) (h : ∃ o, GtPtF.IsNsmul n g o ∧ o.IsZero) :
    ∃ o, GtPtF.IsNsmul (n * d) g o ∧ o.IsZero := by sorry
