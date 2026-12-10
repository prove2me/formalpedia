-- Prove2me | Theorems.hex_cf.hex_78.Thm_GlobalTheory_SlopeRec_LiftData_exists_good_of_field
-- name    : GlobalTheory.SlopeRec.LiftData.exists_good_of_field
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T11:59:09.492008+00:00
-- url     : https://prove2.me/theorems/cf7877f3-3a4f-5b54-8094-f40ccaab5643
-- title:
--   Lift Data: exists good of field
-- statement:
--   The Lift Data construction uses the exists good of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsIsDeepOfField.lean#L281-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsIsDeepOfField.lean#L281-L293

import Mathlib
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharsPrime
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_b3.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsIsDeepOfField
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants Formalism.HN
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
open Formalism.L2.Pj hiding kap
open GlobalTheory.CompHt hiding rhoB
open GlobalTheory.LevDesc GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
variable {T : CoreJ D} (h : T.Q.Pins) {i : Fin D.R.m} (Y : LiftData T i) [StarRing Y.c.F] (CI C2 : ℝ)

theorem GlobalTheory.SlopeRec.LiftData.exists_good_of_field (hT : LawsJ T) (i : Fin D.R.m) (hi : (i : ℕ) + 1 = D.R.m) {l : Level T.Q.H}
    (hl : l.M = levDeep D L ∧ l.A = 1 ∧ T.Q.l.Dvd l) (ht : IsTypeLevel l) (Xo : Moduli (T.Q.Dw ((i : ℕ) + 1)) l)
    (c : Coeff l) (le : T.Q.c.F ≤ c.F)
    (hG : letI := (GlobalTheory.IndefiniteRowSideFullHecke.HalfLatticeTypes.incl (T := T) le).toAlgebra; IsGalois T.Q.c.F c.F)
    (hF : FnAlgClosed Xo c) (hK : KPsiIn (Dw := T.Q.Dw ((i : ℕ) + 1)) c)
    (hs : Real.log (Module.finrank ℚ c.F) ≤ (numAt Q ((i : ℕ) + 1)).dP ∧
      Real.log (rootDiscr c.F) ≤ (numAt Q ((i : ℕ) + 1)).rP)
    (hr : HasLevelRoots D.host T.Q.c.F) {ζ : c.F} (hζ : IsPrimitiveRoot ζ (∏ k, D.host.g k * (D.host.g k - 1))) :
    ∃ Y : LiftData T i, Y.Good Q := by sorry
