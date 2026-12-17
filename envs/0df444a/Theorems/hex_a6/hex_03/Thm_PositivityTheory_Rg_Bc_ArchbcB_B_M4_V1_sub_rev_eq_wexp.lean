-- Prove2me | Theorems.hex_a6.hex_03.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_V1_sub_rev_eq_wexp
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1.sub_rev_eq_wexp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:04:25.2599+00:00
-- url     : https://prove2.me/theorems/a603b93c-dd69-5053-8146-e18078103784
-- title:
--   V1: sub rev eq wexp
-- statement:
--   The V1 construction uses the sub rev eq wexp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/InertDeltaFirstCaseEqPower.lean#L299-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/InertDeltaFirstCaseEqPower.lean#L299-L309

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_84.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_InertDeltaFirstCaseEqPower
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
open PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1.sub_rev_eq_wexp {n : ℕ} (x : Fin n → ℤ) (p : Fin n) : x p - x p.rev = wexp n (lOf x) p := by sorry
