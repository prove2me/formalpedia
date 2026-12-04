-- Prove2me | Theorems.hex_c4.hex_0b.Thm_GlobalTheory_Mem_SymFrameRed_gram_flagV
-- name    : GlobalTheory.Mem.SymFrameRed.gram_flagV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:50:36.706651+00:00
-- url     : https://prove2.me/theorems/c40bd20f-c7cc-5696-ac46-8f1306394f5c
-- title:
--   Sym Frame Red: gram flag V
-- statement:
--   The Sym Frame Red construction uses the gram flag V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricFrameReducesToBasisModPlace.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricFrameReducesToBasisModPlace.lean#L15-L36

import Mathlib
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemUnipSymBc
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_5b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFrameReducesToBasisModPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymFrameRed
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.KppFrameW

theorem GlobalTheory.Mem.SymFrameRed.gram_flagV {M R : Type} [Zero M] [Ring R] (S : AddSubgroup R) (B : M → M → R) {ρ k n : ℕ}
    (hn : n = 2 * ρ + k + 1) (e f e' f' : Fin ρ → M) (b b' : Fin k → M) (z z' : M)
    (hee : ∀ a c, B (e' a) (e c) - (if a = c then 1 else 0) ∈ S)
    (heb : ∀ a j, B (e' a) (b j) ∈ S) (hez : ∀ a, B (e' a) z ∈ S) (hef : ∀ a c, B (e' a) (f c) ∈ S)
    (hbe : ∀ i c, B (b' i) (e c) ∈ S) (hbb : ∀ i j, B (b' i) (b j) - (if i = j then 1 else 0) ∈ S)
    (hbz : ∀ i, B (b' i) z ∈ S) (hbf : ∀ i c, B (b' i) (f c) ∈ S)
    (hze : ∀ c, B z' (e c) ∈ S) (hzb : ∀ j, B z' (b j) ∈ S) (hzz : B z' z - 1 ∈ S) (hzf : ∀ c, B z' (f c) ∈ S)
    (hfe : ∀ a c, B (f' a) (e c) ∈ S) (hfb : ∀ a j, B (f' a) (b j) ∈ S) (hfz : ∀ a, B (f' a) z ∈ S)
    (hff : ∀ a c, B (f' a) (f c) - (if a = c then 1 else 0) ∈ S) (i j : Fin n) :
    B (GlobalTheory.SeeConjRead.flagV ρ k n e' f' b' z' i) (GlobalTheory.SeeConjRead.flagV ρ k n e f b z j) -
      (if i = j then 1 else 0) ∈ S := by sorry
