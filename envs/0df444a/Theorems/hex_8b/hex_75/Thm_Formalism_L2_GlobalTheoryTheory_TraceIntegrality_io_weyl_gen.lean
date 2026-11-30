-- Prove2me | Theorems.hex_8b.hex_75.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_io_weyl_gen
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.io_weyl_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:02:53.589477+00:00
-- url     : https://prove2.me/theorems/8b759e92-80e8-5ea6-a04c-5798f32fa7a1
-- title:
--   Trace Integrality: io weyl gen
-- statement:
--   The Trace Integrality construction uses the io weyl gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ApplyWordMemDualGen.lean#L147-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ApplyWordMemDualGen.lean#L147-L155

import Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.io_weyl_gen (R : Type) [CommRing R] [IsDomain R] [Infinite R] {n : ℕ} (lam σ : Fin n → ℕ) (hσ : Antitone σ)
    (io : ↥(dualWeyl R n n σ) →ₗ[R] MvPolynomial (Fin (n + 1) × Fin n) R) (hio2 : RowNat R σ io)
    (hio3 : HwVal R lam σ io)
    (w : List (Fin n × Fin n × ℕ)) (hwd : applyWord R w (hw R le_rfl σ) ∈ dualWeyl R n n σ) :
    io ⟨_, hwd⟩ = ((Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ lam) (fun i => (σ i : ℤ)) : ℤ) : R) •
      applyWord R (liftWord w) (Formalism.BranchingDeterminantCap.xiB R lam σ) := by sorry
