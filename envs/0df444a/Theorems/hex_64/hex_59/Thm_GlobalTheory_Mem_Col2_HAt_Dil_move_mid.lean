-- Prove2me | Theorems.hex_64.hex_59.Thm_GlobalTheory_Mem_Col2_HAt_Dil_move_mid
-- name    : GlobalTheory.Mem.Col2.HAt.Dil.move_mid
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T21:08:06.12017+00:00
-- url     : https://prove2.me/theorems/6459c973-d401-52fa-ae6d-a033092e26fa
-- title:
--   Dil: move mid
-- statement:
--   The Dil construction uses the move mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiamondOperatorHermitianSideLevelPrime.lean#L162-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiamondOperatorHermitianSideLevelPrime.lean#L162-L192

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_a1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MiddleStepOneLevelProjectionEqChartProjectionStatement
import Definitions.hex_64.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicRelationClassesCoordinatesStatement
import Definitions.hex_90.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalEqOfClassesRelatedAtPlaceStatement
import Definitions.hex_c8.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiamondElementsStepLevelsStatement
import Definitions.hex_ce.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPairMovedOfMultipliesLocalFunctional
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_46.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorHermitianSideLevelPrime
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HAt GlobalTheory.Mem.Col2.HAt.Dil
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.Mem.Col2.HAt.Dil.move_mid (T : FormsTiedSym D u Ch chOf) (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 ≤ D.R.m)
    (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) (c : (D.mem u).C.cls i) (k : ℤ)
    (hk : (k : (D.mem u).A.Fv v) = a)
    (δ : UPts (sigD D) (gramN D i (le_of_succ_m h2)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (hδ : IsDia (T.ch i h1 h2 (chOf i c)).lev (T.atT.eV v).1 (T.atT.eV v).2 k δ) :
    ∃ γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i (le_of_succ_m h2)),
      AdC T i (le_of_succ_m h2) c ((D.fm u).dil i v a c) γ.1 (T.atT.eV v).1 ∧
      Formalism.L2.Forms.mulLat γ.1.1 (clsCrd D u i (le_of_succ_m h2) ((D.fm u).dil i v a c)) =
        clsCrd D u i (le_of_succ_m h2) c ∧
      ∀ (z : Formalism.L2.Forms.Ld D u i (le_of_succ_m h2) ((D.fm u).dil i v a c))
        (z' : Formalism.L2.Forms.Ld D u i (le_of_succ_m h2) c), z'.1 = γ.1.1 *ᵥ z.1 →
        (D.fm u).fv i v _ ((T.lvC i h1 h2).pr v _ z) =
          (a : (D.mem u).A.Fv v) * (D.fm u).fv i v c ((T.lvC i h1 h2).pr v c z') := by sorry
