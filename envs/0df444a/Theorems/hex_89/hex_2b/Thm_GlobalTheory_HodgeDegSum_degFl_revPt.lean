-- Prove2me | Theorems.hex_89.hex_2b.Thm_GlobalTheory_HodgeDegSum_degFl_revPt
-- name    : GlobalTheory.HodgeDegSum.degFl_revPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:35:51.568368+00:00
-- url     : https://prove2.me/theorems/892b9648-0318-55a1-bbaa-c0749379eaf9
-- title:
--   Hodge Deg Sum: deg Fl rev Pt
-- statement:
--   The Hodge Deg Sum construction uses the deg Fl rev Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterPolySumPowFibrePoint.lean#L321-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterPolySumPowFibrePoint.lean#L321-L341

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_4e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterNumRedCloPull
import Definitions.hex_06.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolyHomog
import Definitions.hex_21.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegFlLamAPowVdmCl
import Definitions.hex_8f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDeterminantIso
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_e3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LbIsoDetAffDetOm
import Definitions.hex_d1.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseOfFlagCpt
import Definitions.hex_3d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentBaseDimEqCmTypeCardMulPq
import Definitions.hex_b6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodChernWeilOfGoodTopChernForm
import Definitions.hex_1d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToroidalFlagProportionalityOfGoodChernWeil
import Definitions.hex_75.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolySumPowFibrePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegSum
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.CovTestDR GlobalTheory.VdmFibre GlobalTheory.ProjVar

theorem GlobalTheory.HodgeDegSum.degFl_revPt (ι : Type) [Fintype ι] [DecidableEq ι] {N j : ℕ} (h : j ≤ N) (k : ℕ) :
    degFl ι N (lamA ι N j ^ k * revPt ι N j) = degFl ι N (lamA ι N j ^ k * fibPt ι N j) := by sorry
