-- Prove2me | Theorems.hex_5a.hex_81.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Kap_ordL_prod__6fcc34e8c9ff
-- name    : P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Kap_ordL_prod__6fcc34e8c9ff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:19:50.194531+00:00
-- url     : https://prove2.me/theorems/5a8116eb-965c-5ecc-8e9f-74fd2f7b4d60
-- title:
--   P2 M Positivity Theory Rg Bc Archbc B B M4 Kap ord L prod  6fcc34e8c9ff: P2 M Positivity Theory Rg Bc Archbc B B M4 Kap ord L prod  6fcc34e8c9ff
-- statement:
--   The P2 M Positivity Theory Rg Bc Archbc B B M4 Kap ord L prod  6fcc34e8c9ff construction uses the P2 M Positivity Theory Rg Bc Archbc B B M4 Kap ord L prod  6fcc34e8c9ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/KerConjDiagonalEqSpan.lean#L262-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/KerConjDiagonalEqSpan.lean#L262-L270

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

theorem P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Kap_ordL_prod__6fcc34e8c9ff {ι : Type} (T : Finset ι) (g : ι → L) (hg : ∀ j ∈ T, g j ≠ 0) :
    ordL (∏ j ∈ T, g j) = ∑ j ∈ T, ordL (g j) := by sorry

alias «PositivityTheory».«Rg».«Bc».«ArchbcB».«B».«M4».«Kap».«ordL_prod'» := P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Kap_ordL_prod__6fcc34e8c9ff
