-- Prove2me | Theorems.hex_69.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_adj_norm
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.adj_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:40.861165+00:00
-- url     : https://prove2.me/theorems/698a820e-9960-5a41-9418-24f3dd70187d
-- title:
--   Trace Integrality: adj norm
-- statement:
--   The Trace Integrality construction uses the adj norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L308-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L308-L376

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.adj_norm {n : ℕ} (lt : DomWeight (n + 1)) (sg : DomWeight n) (h0 : lt.w (Fin.last n) = 0)
    (hI : Interlace lt sg) (T : ℕ) (hT : 0 < T) (G : GL (Fin (n + 1)) ℂ)
    (hG : (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = scaleMat n T)
    (io : ↥(dualWeyl ℂ n n (sgNat sg)) →ₗ[ℂ] MvPolynomial (Fin (n + 1) × Fin n) ℂ)
    (hio2 : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (f f' : ↥(dualWeyl ℂ n n (sgNat sg))),
        (f' : MvPolynomial (Fin n × Fin n) ℂ) = rowAct ℂ g (f : MvPolynomial (Fin n × Fin n) ℂ) →
          io f' = rowAct ℂ (Formalism.BranchingDeterminantCap.extM ℂ g) (io f))
    (hio3 : ∀ h : ↥(dualWeyl ℂ n n (sgNat sg)), (h : MvPolynomial (Fin n × Fin n) ℂ) = hw ℂ le_rfl (sgNat sg) →
        io h = ((Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ (lamNat lt)) (fun i => (sgNat sg i : ℤ)) : ℤ) : ℂ) •
          Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg))
    (hio4 : ∀ f, ∀ m ∈ (io f).support, rowDeg m (Fin.last n) = ∑ i, (lamNat lt i - sgNat sg i))
    (P0 : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ)
    (hP0V : ∀ F, P0 F ∈ delSq ℂ n sg)
    (hP0 : ∀ F v (hv : v ∈ delSq ℂ n sg) (hy : dpow n sg.detShift.toNat * v ∈ dualWeyl ℂ n n (sgNat sg)),
      fockF (P0 F) v = fockF F (rename (colEmb (n + 1) n) (io ⟨_, hy⟩)))
    (F : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) :
    (fockF (P0 F) (P0 F)).re ≤
      ((1 / Real.sqrt T) ^ (2 * ∑ i, (lamNat lt i - sgNat sg i)) *
        ((Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ (lamNat lt)) (fun i => (sgNat sg i : ℤ)) : ℤ) : ℝ) ^ 2 *
        (fockF (Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg)) (Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg))).re /
        (fockF (hw ℂ le_rfl sg.natW) (hw ℂ le_rfl sg.natW)).re) *
      (fockF (sqAct ℂ (n + 1) lt G F) (sqAct ℂ (n + 1) lt G F)).re := by sorry
