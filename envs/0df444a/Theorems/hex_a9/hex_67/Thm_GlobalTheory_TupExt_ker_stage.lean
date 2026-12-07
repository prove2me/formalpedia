-- Prove2me | Theorems.hex_a9.hex_67.Thm_GlobalTheory_TupExt_ker_stage
-- name    : GlobalTheory.TupExt.ker_stage
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T20:02:27.833234+00:00
-- url     : https://prove2.me/theorems/a967db7f-5340-580e-9582-12389472331b
-- title:
--   Tup Ext: ker stage
-- statement:
--   The Tup Ext construction uses the ker stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsModelsExt.lean#L132-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsModelsExt.lean#L132-L158

import Mathlib
import Definitions.hex_1f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfExt
import Definitions.hex_3b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMeasY
import Definitions.hex_7d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelsWith
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_43.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelsExt
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TupExt
open Formalism.IndefR.Lev Formalism.IndefR.Cx
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T N : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {R : RealDat D A Ks} {V : NewLev D N} {X : NewFam A N}
set_option maxHeartbeats 2000000

theorem GlobalTheory.TupExt.ker_stage (hc : R.IsChain) (hp : R.IsThP) (hL : (extL R.toLevCh V).Is (.inl A.μ0)) (Y : NewReal R V X) (h : FamC Y)
    (hm : ModC (extR R Y)) : ∃ Y' : NewReal R V X, FamC Y' ∧ ModC (extR R Y') ∧ KerC (extR R Y') := by sorry
