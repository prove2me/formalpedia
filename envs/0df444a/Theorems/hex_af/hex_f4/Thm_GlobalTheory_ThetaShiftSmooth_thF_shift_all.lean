-- Prove2me | Theorems.hex_af.hex_f4.Thm_GlobalTheory_ThetaShiftSmooth_thF_shift_all
-- name    : GlobalTheory.ThetaShiftSmooth.thF_shift_all
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:37:16.727201+00:00
-- url     : https://prove2.me/theorems/aff4783d-829b-54d6-8aca-bac147c2eab3
-- title:
--   Theta Shift Smooth: th F shift all
-- statement:
--   The Theta Shift Smooth construction uses the th F shift all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftIntertwinesLiftsSmoothVectors.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftIntertwinesLiftsSmoothVectors.lean#L54-L57

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_7c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftIntertwinesLevelLiftsLowestKTypeStatement
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_bf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActionPreservesPrincipalFlagMultiplic
import Definitions.hex_fc.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftIntertwinesLiftsSmoothVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ThetaShiftSmooth
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.ThetaShiftSmooth.thF_shift_all : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.IsModels → R.IsThP → ∀ (i : Fin D.R.m) (t : T) (g0 : G0 R.Pg D.R.r) κ κ', IsLevelLift (Vc D i) (R.βV i) (R.datVt i t) g0 κ → IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) g0 κ' → ∀ y y' : (R.HV i t).H, (∀ h, R.extV i t y' h = (levChi _ (R.βV i) (flagL (R.datVt i t)) κ)⁻¹ • R.extV i t y (h * κ)) → ∀ (v : (R.MW i (sg0 D A)).Vec) (x : GA D (Wc D i)), R.thF i t y' v x = R.thF i t y v (x * κ') := by sorry
