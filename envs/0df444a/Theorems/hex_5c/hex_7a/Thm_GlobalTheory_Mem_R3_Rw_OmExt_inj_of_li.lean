-- Prove2me | Theorems.hex_5c.hex_7a.Thm_GlobalTheory_Mem_R3_Rw_OmExt_inj_of_li
-- name    : GlobalTheory.Mem.R3.Rw.OmExt.inj_of_li
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:15:11.101783+00:00
-- url     : https://prove2.me/theorems/5c7a55af-8397-5914-97f2-d6028be86c20
-- title:
--   Om Ext: inj of li
-- statement:
--   The Om Ext construction uses the inj of li property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormalisedDataCoefficientMapInjective.lean#L52-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormalisedDataCoefficientMapInjective.lean#L52-L72

import Mathlib
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCastMap
import Definitions.hex_5a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelSame
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedDataCoefficientMapInjective
import Theorems.hex_40.hex_fe.Thm_Formalism_IndefR_Cx_inj_of_li
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.Mem GlobalTheory.Mem.R3.Tr
open Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.RealGeo GlobalTheory.OneMapAll GlobalTheory.FieldBC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.OmExt

theorem GlobalTheory.Mem.R3.Rw.OmExt.inj_of_li {L K I W : Type} [Field L] [CharZero L] [Field K] [Fintype I] [AddCommGroup W] [Module ℂ W] {n : ℕ} (lam : I → DomWeight n)
    {σL : L →+* ℂ} {σK : K →+* ℂ} (jL : L →+* K) (s : Function.Surjective jL)
    {cL : VV L lam →ₛₗ[σL] W} {cK : VV K lam →ₛₗ[σK] W}
    (hc : ∀ v : VV L lam, ∃ v' : VV K lam, (v' : Pol K I n) = MvPolynomial.map jL (v : Pol L I n) ∧ cK v' = cL v)
    (hli : LinearIndependent ℂ fun i => cL (bVV L lam i)) : Function.Injective cK := by sorry
