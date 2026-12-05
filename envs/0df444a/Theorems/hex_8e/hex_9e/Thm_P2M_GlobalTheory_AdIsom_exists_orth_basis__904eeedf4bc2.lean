-- Prove2me | Theorems.hex_8e.hex_9e.Thm_P2M_GlobalTheory_AdIsom_exists_orth_basis__904eeedf4bc2
-- name    : P2M_GlobalTheory_AdIsom_exists_orth_basis__904eeedf4bc2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:57:40.309737+00:00
-- url     : https://prove2.me/theorems/8e9e8446-1a14-5d08-bb91-913e660b1932
-- title:
--   P2 M Global Theory Ad Isom exists orth basis  904eeedf4bc2: P2 M Global Theory Ad Isom exists orth basis  904eeedf4bc2
-- statement:
--   The P2 M Global Theory Ad Isom exists orth basis  904eeedf4bc2 construction uses the P2 M Global Theory Ad Isom exists orth basis  904eeedf4bc2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGLOfIsVecBasisAt.lean#L240-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGLOfIsVecBasisAt.lean#L240-L249

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}

theorem P2M_GlobalTheory_AdIsom_exists_orth_basis__904eeedf4bc2 {V : HSp D} {Λ : Lat V} (hΛ : IsSelfDualC V Λ) {S : Finset (Pl D.host.E)}
    (hS : IndefiniteRowSideFullHecke.FlatSpaceComponents.IsSplitSet S) {n : ℕ} (B : Pl D.host.E → Matrix (Fin V.rank) (Fin n) (EAf D))
    (h : ∀ w ∈ S, IsBasisAt V w Λ (B w)) :
    ∃ β : GL (Fin V.rank) (EAf D), Λ = lat β ∧ gramOf V β = 1 ∧
      ∀ w ∈ S, idem w • (HMul.hMul β.val (idM (EAf D) V.rank n)) = B w := by sorry

alias «GlobalTheory».«AdIsom».«exists_orth_basis'» := P2M_GlobalTheory_AdIsom_exists_orth_basis__904eeedf4bc2
