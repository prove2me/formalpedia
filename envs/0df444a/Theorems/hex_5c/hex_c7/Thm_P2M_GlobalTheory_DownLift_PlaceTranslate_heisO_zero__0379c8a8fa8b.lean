-- Prove2me | Theorems.hex_5c.hex_c7.Thm_P2M_GlobalTheory_DownLift_PlaceTranslate_heisO_zero__0379c8a8fa8b
-- name    : P2M_GlobalTheory_DownLift_PlaceTranslate_heisO_zero__0379c8a8fa8b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:54:58.982+00:00
-- url     : https://prove2.me/theorems/5cc7b480-0e25-5982-a86e-ddb0d181eba9
-- title:
--   P2 M Global Theory Down Lift Place Translate heis O zero  0379c8a8fa8b: P2 M Global Theory Down Lift Place Translate heis O zero  0379c8a8fa8b
-- statement:
--   The P2 M Global Theory Down Lift Place Translate heis O zero  0379c8a8fa8b construction uses the P2 M Global Theory Down Lift Place Translate heis O zero  0379c8a8fa8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalHeisenbergSpanPreservesTypeRelations.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalHeisenbergSpanPreservesTypeRelations.lean#L69-L70

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_ae.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalHeisenbergSpanPreservesTypeRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.PlaceTranslate
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem P2M_GlobalTheory_DownLift_PlaceTranslate_heisO_zero__0379c8a8fa8b (ψ : AddChar (AF D.host.F) ℂ) (S T' : HSp D) (u : WO S T') : heisO ψ S T' u 0 = 0 := by sorry

alias «GlobalTheory».«DownLift».«PlaceTranslate».«heisO_zero'» := P2M_GlobalTheory_DownLift_PlaceTranslate_heisO_zero__0379c8a8fa8b
