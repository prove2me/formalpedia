-- Prove2me | Theorems.hex_51.hex_8a.Thm_GlobalTheory_Mem_R3_DTheta_iota_eq_gen
-- name    : GlobalTheory.Mem.R3.DTheta.iota_eq_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:49:00.288585+00:00
-- url     : https://prove2.me/theorems/518aaa4b-adc1-5b14-a96c-1a05d60bb810
-- title:
--   DTheta: iota eq gen
-- statement:
--   The DTheta construction uses the iota eq gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodProjectorSmallestSpaceForms.lean#L54-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodProjectorSmallestSpaceForms.lean#L54-L135

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm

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
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
set_option maxHeartbeats 2000000

theorem GlobalTheory.Mem.R3.DTheta.iota_eq_gen (X : RowSide D EE) (C : ChainReal D) (b : Bool) (I : RowIds X C b) {n : ℕ}
    {bs : OrthonormalBasis (Fin n) ℂ EE} {ty : Fin n → D.what₂.FT} (hR : RowSideReal X C b I bs ty)
    (μ : D.what₂.Tup) (hμ : Used0 D μ) (hok : C.IoOK b μ) (hm : 0 < D.R.m)
    (hLev : ∀ k (_ : k + 1 ≤ D.R.m - 1) (y : C.CC b μ (k + 1)), (y : C.Amb (k + 1)) ∈ C.CCP b μ (k + 1) →
      ((C.ioC b μ k y : C.CC b μ k) : C.Amb k) ∈ C.CCP b μ k)
    (hLevX : ∀ y : C.CCX b μ, (y : C.AmbX) ∈ C.CCXP b μ →
      ((C.ioX b μ y : C.CC b μ (D.R.m - 1)) : C.Amb (D.R.m - 1)) ∈ C.CCP b μ (D.R.m - 1))
    (pE : C.Amb 0 → C.Amb 0)
    (hE : ∀ w : C.Amb 0, w ∈ C.CCP b μ 0 → pE w ∈ C.EEc b ∧ ∀ c ∈ C.EEc b, C.ipE b c w = C.ipE b c (pE w))
    (a : X.Amb μ) (u : C.CCX b μ) (hu : ((I.jX μ hμ ((X.multTop μ).symm a) : C.CCXP b μ) : C.AmbX) = u) :
    ((I.jE (X.iota μ a) : C.EEc b) : C.Amb 0) =
      pE ((Lift.dnFrom (C.CC b μ) (C.ioC b μ) (D.R.m - 1) (C.ioX b μ u) : C.CC b μ 0) : C.Amb 0) := by sorry
