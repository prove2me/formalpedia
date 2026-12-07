-- Prove2me | Theorems.hex_8b.hex_48.Thm_GlobalTheory_LiftGroupEquiv_th_thG_act
-- name    : GlobalTheory.LiftGroupEquiv.th_thG_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:34:48.244944+00:00
-- url     : https://prove2.me/theorems/8b4800c3-1ee4-5d07-b9c0-f5a47824cf90
-- title:
--   Lift Group Equiv: th th G act
-- statement:
--   The Lift Group Equiv construction uses the th th G act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThThGAct.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThThGAct.lean#L15-L27

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_0d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainCompositeLiftIntertwinesFiniteGroupActionsStatement
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaProjectionIntertwinesLevelLiftsStatement
import Definitions.hex_79.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActEqTranslate
import Definitions.hex_0f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActEqTranslateLiftV
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThThGAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.LiftGroupEquiv.th_thG_act : GlobalTheory.Published.CuspRapidDecay → ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Hk3.Core R F → (∀ t (g : G) (x : (A.fam.R t).S.Forms), R.Th t (R.jX t ((A.fam.R t).r g x)) = R.gE g (R.Th t (R.jX t x))) ∧ ∀ i t (g : G) (x : (A.fam.L i t).S.Forms), R.thG i t (R.jV i t ((A.fam.L i t).r g x)) = R.gW i (sg0 D A) g (R.thG i t (R.jV i t x)) := by sorry
