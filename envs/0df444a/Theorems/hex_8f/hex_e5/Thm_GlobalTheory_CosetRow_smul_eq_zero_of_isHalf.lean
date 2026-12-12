-- Prove2me | Theorems.hex_8f.hex_e5.Thm_GlobalTheory_CosetRow_smul_eq_zero_of_isHalf
-- name    : GlobalTheory.CosetRow.smul_eq_zero_of_isHalf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:57:42.487367+00:00
-- url     : https://prove2.me/theorems/8fe522a2-1a2c-52da-a485-f1fd9ca9058d
-- title:
--   Coset Row: smul eq zero of is Half
-- statement:
--   The Coset Row construction uses the smul eq zero of is Half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsThetaAtHalfExtensionLatticeIndicatorFn.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsThetaAtHalfExtensionLatticeIndicatorFn.lean#L33-L36

import Mathlib
import Definitions.hex_da.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMemLatOIdem
import Definitions.hex_d7.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSBHalfHalfExtensionLatticeIndicatorFnStatement
import Definitions.hex_b9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaAtHalfExtensionLatticeIndicatorFn
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.CosetRow
variable {D : D7} {m n : ℕ}

theorem GlobalTheory.CosetRow.smul_eq_zero_of_isHalf {e e' : AE D} (h : e' * e = 0) {x : Mx D m n} (hx : IsHalf e x) : e' • x = 0 := by sorry
