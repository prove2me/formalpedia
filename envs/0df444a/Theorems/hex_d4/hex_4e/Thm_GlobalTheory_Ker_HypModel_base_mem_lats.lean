-- Prove2me | Theorems.hex_d4.hex_4e.Thm_GlobalTheory_Ker_HypModel_base_mem_lats
-- name    : GlobalTheory.Ker.HypModel.base_mem_lats
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:15:20.258762+00:00
-- url     : https://prove2.me/theorems/d44ecdbd-4898-57db-bc1f-85ccfa4e211c
-- title:
--   Hyp Model: base mem lats
-- statement:
--   The Hyp Model construction uses the base mem lats property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HaarFundamentalDomain/ExistsHaarFundDom.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HaarFundamentalDomain/ExistsHaarFundDom.lean#L49-L51

import Mathlib
import Definitions.hex_bf.hex_b5.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_KernelSt
import Definitions.hex_09.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCtxBase
import Definitions.hex_94.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionFundamentalDomainInnerProductBasic
import Definitions.hex_5d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsWeakOneOfRankZero
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_dc.hex_91.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_ExistsHaarFundDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.HypModel

theorem GlobalTheory.Ker.HypModel.base_mem_lats {D : D7} {S T : HSp D} (C : Ctx S T) (Lv : SW.Level C.X) : C.X.Λ ∈ Lv.lats := by sorry
