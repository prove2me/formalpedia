-- Prove2me | Theorems.hex_ad.hex_eb.Thm_GlobalTheory_ExpImage_Expand_qB_eq
-- name    : GlobalTheory.ExpImage.Expand.qB_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:37:07.370553+00:00
-- url     : https://prove2.me/theorems/adebdbf6-4a1d-532a-aa92-2b1da377636b
-- title:
--   Expand: q B eq
-- statement:
--   The Expand construction uses the q B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusSolutionExpansionModFiltration.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusSolutionExpansionModFiltration.lean#L43-L44

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_a1.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEquationLiftAinfStatement
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerEpsilonRootPowSubZetaExpMemFiltrationStatement
import Definitions.hex_b8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSolutionExpansionModFiltration
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage GlobalTheory.ExpImage.Expand
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}

theorem GlobalTheory.ExpImage.Expand.qB_eq (z : ℚ_[l]) : qB P z = oB P (algebraMap ℚ_[l] (Om l) z) := by sorry
