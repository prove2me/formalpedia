-- Prove2me | Theorems.hex_91.hex_ea.Thm_GeneralizedPerspectiveFunction_jointlyConvexOn_generalizedPerspective_psdSet_pdSet
-- name    : GeneralizedPerspectiveFunction.jointlyConvexOn_generalizedPerspective_psdSet_pdSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:27.270295+00:00
-- url     : https://prove2.me/theorems/91ea8fa4-21af-5809-9f90-a9dbf459e08b
-- title:
--   Generalized Perspective Function: jointly Convex On generalized Perspective psd Set pd Set
-- statement:
--   Source: A. Ebadian, I. Nikoufar, M. Eshaghi Gordji, "Perspectives of matrix convex functions",
--   PNAS 108(18) (2011), 7313--7314, Theorem 2.5. Only the forward direction of the necessary and
--   sufficient condition. Localized to psdSet × pdSet under f(0)≤0.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/GeneralizedPerspectiveFunction.lean#L443-L453
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/GeneralizedPerspectiveFunction.lean#L443-L453

import Definitions.hex_96.hex_17.Def_Quantum_TraceInequality_JensenOperatorInequality
import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
set_option autoImplicit true
open GeneralizedPerspectiveFunction
universe u
open LownerHeinzTheorem
open JensenOperatorInequality
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]

theorem GeneralizedPerspectiveFunction.jointlyConvexOn_generalizedPerspective_psdSet_pdSet
    {f h : ℝ → ℝ}
    (hf : OperatorConvexIciAllContNonposAtZero.{u} f)
    (hconc : OperatorConcaveOn (ℋ := ℋ) (Set.Ioi (0 : ℝ)) h)
    (hcont : ContinuousOn h (Set.Ioi (0 : ℝ)))
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < h x) :
    JointlyConvexOn (psdSet (ℋ := ℋ)) pdSet (fun A B ↦ (f Δ h) A B) := by sorry
