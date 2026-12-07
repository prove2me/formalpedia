-- Prove2me | Theorems.hex_cd.hex_08.Thm_P2M_GlobalTheory_SphGlobX_ev_mem_adm__c3ec9929638a
-- name    : P2M_GlobalTheory_SphGlobX_ev_mem_adm__c3ec9929638a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:19.625483+00:00
-- url     : https://prove2.me/theorems/cd08d0f8-d7e2-59de-a6a9-0bc0853c53e4
-- title:
--   P2 M Global Theory Sph Glob X ev mem adm  c3ec9929638a: P2 M Global Theory Sph Glob X ev mem adm  c3ec9929638a
-- statement:
--   The P2 M Global Theory Sph Glob X ev mem adm  c3ec9929638a construction uses the P2 M Global Theory Sph Glob X ev mem adm  c3ec9929638a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeStabilizersFixVacuaFixesPureTensorLeft.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeStabilizersFixVacuaFixesPureTensorLeft.lean#L56-L64

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DarbouxModelAlgebraicVectorsLeAdelicSchwartzStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_0a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchFiniteSetVacuum
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdelicUnitaryProdLocalPointsMulLatticeStab
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_b5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoUnitaryGroupIdempotentLocalizationFiniteSStatement
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_23.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeStabilizersFixVacuaFixesPureTensorLeft
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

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
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.FinDecomp
open GlobalTheory GlobalTheory.SphGlobX
open scoped Classical

theorem P2M_GlobalTheory_SphGlobX_ev_mem_adm__c3ec9929638a {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (x : κ → AF F) :
    (LinearMap.proj x : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ) ∈ (GlobalTheory.WeilM.adeleClass F).adm κ := by sorry

alias «GlobalTheory».«SphGlobX».«ev_mem_adm'» := P2M_GlobalTheory_SphGlobX_ev_mem_adm__c3ec9929638a
