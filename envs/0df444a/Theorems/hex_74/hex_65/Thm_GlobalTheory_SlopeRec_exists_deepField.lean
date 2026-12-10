-- Prove2me | Theorems.hex_74.hex_65.Thm_GlobalTheory_SlopeRec_exists_deepField
-- name    : GlobalTheory.SlopeRec.exists_deepField
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:06:50.089656+00:00
-- url     : https://prove2.me/theorems/7465701c-c686-5f28-bcd7-850cc87f4e04
-- title:
--   Slope Rec: exists deep Field
-- statement:
--   The Slope Rec construction uses the exists deep Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsCharsPrime.lean#L68-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsCharsPrime.lean#L68-L96

import Mathlib
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_8e.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HalfLatticeTypes
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffTypeNormsPrincipal
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharsPrime
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le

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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj hiding kap
open GlobalTheory.LevDesc GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.SlopeRec.exists_deepField (T : CoreJ D) {j : ℕ} (hpos : 1 ≤ (T.Q.Dw j).p + (T.Q.Dw j).q) {l : Level T.Q.H}
    (Xo : Moduli (T.Q.Dw j) l) {n : ℕ} (hn : n ≠ 0) :
    ∃ (c : Coeff l) (le : T.Q.c.F ≤ c.F),
      (letI := (GlobalTheory.IndefiniteRowSideFullHecke.HalfLatticeTypes.incl (T := T) le).toAlgebra; IsGalois T.Q.c.F c.F) ∧ FnAlgClosed Xo c ∧
        KPsiIn (Dw := T.Q.Dw j) c ∧ ∃ ζ : c.F, IsPrimitiveRoot ζ n := by sorry
