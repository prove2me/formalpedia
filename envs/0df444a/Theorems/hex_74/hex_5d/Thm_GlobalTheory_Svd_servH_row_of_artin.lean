-- Prove2me | Theorems.hex_74.hex_5d.Thm_GlobalTheory_Svd_servH_row_of_artin
-- name    : GlobalTheory.Svd.servH_row_of_artin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T17:04:28.911189+00:00
-- url     : https://prove2.me/theorems/745dd0b1-f53f-59c7-bb53-308c2472b93c
-- title:
--   Svd: serv H row of artin
-- statement:
--   The Svd construction uses the serv H row of artin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BundleBothPartsOfStandardKernelOfGlobalArtinReci.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BundleBothPartsOfStandardKernelOfGlobalArtinReci.lean#L15-L24

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmGoodModelOfGlobalArtinReciprocity
import Definitions.hex_43.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertThetaAdmissibilityOfComplexMultiplication
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGenusOneFormalIsoOfUnramifiedGoodReduction
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TorsionTaylorAlgebraicLatticeExistsOfCm
import Definitions.hex_02.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntInertOfComplexMultiplicationCondition
import Definitions.hex_de.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BundleBothPartsOfStandardKernelAndSixHypothesesStatement
import Definitions.hex_a9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BundleBothPartsOfStandardKernelOfGlobalArtinReci
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Svd

theorem GlobalTheory.Svd.servH_row_of_artin :
    GlobalTheory.Published.GlobalArtinReciprocity → ∀ {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd)
      (ker : ∀ (D : D7) (O : Obj D) (c : ℝ), Bd D O c → KerEntTied O.ex),
      (∀ K X f T c, Q K X f T c → positionOf HasPart K X f T c) →
      RowE Q Lk (fun _ D O c b => StdTie D O (ker D O c b)) → Row Q Lk (ServH ker) := by sorry
