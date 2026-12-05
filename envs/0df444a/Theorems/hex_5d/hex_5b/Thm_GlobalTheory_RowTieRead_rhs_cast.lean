-- Prove2me | Theorems.hex_5d.hex_5b.Thm_GlobalTheory_RowTieRead_rhs_cast
-- name    : GlobalTheory.RowTieRead.rhs_cast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:47:22.772522+00:00
-- url     : https://prove2.me/theorems/5d5b37ea-456f-5879-ade9-1137d179b312
-- title:
--   Row Tie Read: rhs cast
-- statement:
--   The Row Tie Read construction uses the rhs cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeakCompatibilityOfRealRowSideAdelicChain.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeakCompatibilityOfRealRowSideAdelicChain.lean#L108-L114

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_6f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakCompatibilityOfRealRowSideAdelicChain
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.RecTie
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.RowTieRead
open GlobalTheory.HilbertLevels
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
variable (I : RowIds (RowSide.sharp D) (toChainReal R F tupT hm hTop) true)

theorem GlobalTheory.RowTieRead.rhs_cast (μ : D.what₂.Tup) (hμ : Used0 D μ) {k k' : ℕ} (h : k = k')
    (a : SmT (R.MY k) →ₗ[ℂ] GA D (Yc D k) → ℂ) (x : D.what₂.Mult μ k) :
    (cW F k : ℂ) * ipT (R.MY k) (nuW R F (tupT μ) k) (fdW R (tupT μ) k) a (eW R F tupT hm hTop I μ hμ k x).1 =
      (cW F k' : ℂ) * ipT (R.MY k') (nuW R F (tupT μ) k') (fdW R (tupT μ) k')
        (cast (congrArg (fun i => SmT (R.MY i) →ₗ[ℂ] GA D (Yc D i) → ℂ) h) a)
        (eW R F tupT hm hTop I μ hμ k' (cast (congrArg (D.what₂.Mult μ) h) x)).1 := by sorry
