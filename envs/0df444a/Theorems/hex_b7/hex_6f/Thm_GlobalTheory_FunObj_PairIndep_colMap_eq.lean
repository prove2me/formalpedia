-- Prove2me | Theorems.hex_b7.hex_6f.Thm_GlobalTheory_FunObj_PairIndep_colMap_eq
-- name    : GlobalTheory.FunObj.PairIndep.colMap_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:57:41.14501+00:00
-- url     : https://prove2.me/theorems/b76fa4ad-eba3-5cf5-8b66-87f04cbe22e6
-- title:
--   Pair Indep: col Map eq
-- statement:
--   The Pair Indep construction uses the col Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridKernelPairingIndependentOfExpansion.lean#L299-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridKernelPairingIndependentOfExpansion.lean#L299-L307

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_57.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaAtOfVac
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfThetaAt
import Definitions.hex_8b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaKernelSeriesUnique
import Definitions.hex_53.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearVanishOfProdVanishStatement
import Definitions.hex_4a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridKernelPairingIndependentOfExpansion
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.ChiGrid GlobalTheory.FunObj Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.PairIndep
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable {W : G.Weil} {U : Set T}

theorem GlobalTheory.FunObj.PairIndep.colMap_eq (S : GridChoice W U) (t : T) (e : AE D) (d : PureDat G t)
    (h : ∀ k, S.Z.vec (intersection_update_fsHerm_neg_one d k) = tOp W S.Z (pr D t k) e (intersection_update_fsHerm_neg_one d k).fn ∧ (intersection_update_fsHerm_neg_one d k).fn ∈ aSub S t e k)
    (x : ∀ j, FinPt G (.top j)) : S.colMap d x = colOf S t e (gd S t e d) x := by sorry
