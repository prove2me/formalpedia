-- Prove2me | Theorems.hex_ad.hex_6d.Thm_GlobalTheory_LinkProd_star_psi
-- name    : GlobalTheory.LinkProd.star_psi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T21:01:29.249248+00:00
-- url     : https://prove2.me/theorems/ad6d455d-1d81-55aa-a31b-978fc135c2f3
-- title:
--   Link Prod: star psi
-- statement:
--   The Link Prod construction uses the star psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PeriodAllDataProductsEqFourierJacobiPeriod.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PeriodAllDataProductsEqFourierJacobiPeriod.lean#L23-L29

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_1f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiActionsMatchThroughLinkMap
import Definitions.hex_45.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiKernelEqWeilRepresentationApply
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaTensorRuleOrthogonalSumSource
import Definitions.hex_f2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepConjSourceLineEqTargetLine
import Definitions.hex_15.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumHermitianPair
import Definitions.hex_fd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinkedLineVectorsInvertibleOnThetaFunctionsStatement
import Definitions.hex_df.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodAllDataProductsEqFourierJacobiPeriod
import Theorems.hex_36.hex_07.Thm_GlobalTheory_LinkInvTheta_star_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.LinkProd
variable {D : D7}

theorem GlobalTheory.LinkProd.star_psi {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (a : AF D.host.F) : star (ψ a) = ψ (-a) := by sorry
