-- Prove2me | Theorems.hex_6a.hex_f4.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Kap_ordL_zero__046c80237974
-- name    : P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Kap_ordL_zero__046c80237974
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:20:03.10879+00:00
-- url     : https://prove2.me/theorems/6af499a4-9c37-5ab1-b684-71573edf6218
-- title:
--   P2 M Positivity Theory Rg Bc Archbc B B M4 Kap ord L zero  046c80237974: P2 M Positivity Theory Rg Bc Archbc B B M4 Kap ord L zero  046c80237974
-- statement:
--   The P2 M Positivity Theory Rg Bc Archbc B B M4 Kap ord L zero  046c80237974 construction uses the P2 M Positivity Theory Rg Bc Archbc B B M4 Kap ord L zero  046c80237974 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/KerConjDiagonalEqSpan.lean#L258-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/KerConjDiagonalEqSpan.lean#L258-L260

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_37.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetChangeOfBasesStatement
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_e4.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_KerConjDiagonalEqSpan
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4 PositivityTheory.Rg.Bc.ArchbcB.B.M4.Kap
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Kap_ordL_zero__046c80237974 : ordL (0 : L) = 0 := by sorry

alias «PositivityTheory».«Rg».«Bc».«ArchbcB».«B».«M4».«Kap».«ordL_zero'» := P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Kap_ordL_zero__046c80237974
