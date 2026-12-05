-- Prove2me | Theorems.hex_a0.hex_e0.Thm_GlobalTheory_Mem_R3_DTheta_thDn_eq_dnFrom
-- name    : GlobalTheory.Mem.R3.DTheta.thDn_eq_dnFrom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:48:26.770369+00:00
-- url     : https://prove2.me/theorems/a0e0a1da-e765-5604-b71e-73e8dad586fb
-- title:
--   DTheta: th Dn eq dn From
-- statement:
--   The DTheta construction uses the th Dn eq dn From property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodProjectorSmallestSpaceForms.lean#L318-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodProjectorSmallestSpaceForms.lean#L318-L332

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.R3.DTheta.thDn_eq_dnFrom (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m)
    (hTop : TopMultH R) (b : Bool) (μ : D.what₂.Tup) (u : (toChainReal R F tupT hm hTop).CCX b μ)
    (y' : (R.HX (tupT μ)).H) (hu : u.1 = R.cX.toMap R.prX ((R.HX (tupT μ)).e y')) :
    (Lift.dnFrom ((toChainReal R F tupT hm hTop).CC b μ) ((toChainReal R F tupT hm hTop).ioC b μ) (D.R.m - 1)
      ((toChainReal R F tupT hm hTop).ioX b μ u)).1 = R.thDn (tupT μ) y' := by sorry
