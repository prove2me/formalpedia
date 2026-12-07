-- Prove2me | Theorems.hex_bb.hex_7f.Thm_P2M_GlobalTheory_SquareAgree_KerStabCpt_isHecke_quot__2f052662507e
-- name    : P2M_GlobalTheory_SquareAgree_KerStabCpt_isHecke_quot__2f052662507e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:45:10.208484+00:00
-- url     : https://prove2.me/theorems/bb7f15b5-6f8b-519f-8b31-b8d5adeb4fdd
-- title:
--   P2 M Global Theory Square Agree Ker Stab Cpt is Hecke quot  2f052662507e: P2 M Global Theory Square Agree Ker Stab Cpt is Hecke quot  2f052662507e
-- statement:
--   The P2 M Global Theory Square Agree Ker Stab Cpt is Hecke quot  2f052662507e construction uses the P2 M Global Theory Square Agree Ker Stab Cpt is Hecke quot  2f052662507e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawUnfoldingLimit.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawUnfoldingLimit.lean#L26-L29

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubGAlgDOne
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKerPD
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawUnfoldingValueStatement
import Definitions.hex_7a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOneParameterSubgroupMaxCompactSkewHermitiaStatement
import Definitions.hex_46.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaPairCompactLineActionStatement
import Definitions.hex_eb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawUnfoldingLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory GlobalTheory.SquareAgree GlobalTheory.SquareAgree.KerStabCpt

theorem P2M_GlobalTheory_SquareAgree_KerStabCpt_isHecke_quot__2f052662507e {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {χ χ' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chr F E} (h : GlobalTheory.LFun.IsHecke F E χ) (h' : GlobalTheory.LFun.IsHecke F E χ') :
    GlobalTheory.LFun.IsHecke F E (χ / χ') := by sorry

alias «GlobalTheory».«SquareAgree».«KerStabCpt».«isHecke_quot'» := P2M_GlobalTheory_SquareAgree_KerStabCpt_isHecke_quot__2f052662507e
