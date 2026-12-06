-- Prove2me | Theorems.hex_4e.hex_e4.Thm_GlobalTheory_ConjSpace_mem_conjLat_iff
-- name    : GlobalTheory.ConjSpace.mem_conjLat_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:09:36.035283+00:00
-- url     : https://prove2.me/theorems/4ee4eb64-59ad-5aae-80da-28e65b5cc87b
-- title:
--   Conj Space: mem conj Lat iff
-- statement:
--   The Conj Space construction uses the mem conj Lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualOrientedModelConjugateHermitian.lean#L104-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualOrientedModelConjugateHermitian.lean#L104-L118

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DownRight
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndexBoundAll
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareThetaTripleExistsSignatureRankSumLt
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualOrientedModelConjugateHermitian
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ConjSpace
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc HasSig)
open scoped Matrix
variable {D : D7}
variable {B : Base D.host.F D.host.E} {n r s : ℕ} {V : Spc D.host.F D.host.E n}

theorem GlobalTheory.ConjSpace.mem_conjLat_iff (hV : V.IsHerm D.sp.cm.sig B r s) (z : Fin n → D.host.E) :
    z ∈ conjLat V.L ↔ ∀ x ∈ conjLat V.L, IsIntegral ℤ (∑ i, ∑ j, star (x i) * V.J i j * z j) := by sorry
