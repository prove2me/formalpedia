-- Prove2me | Theorems.hex_79.hex_5e.Thm_GlobalTheory_ThetaShift_Wop_add_lattice
-- name    : GlobalTheory.ThetaShift.Wop_add_lattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:03:19.527335+00:00
-- url     : https://prove2.me/theorems/795e3ae5-ad71-5834-a978-7dc4842512b4
-- title:
--   Theta Shift: Wop add lattice
-- statement:
--   The Theta Shift construction uses the Wop add lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WopAddLattice.lean#L69-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WopAddLattice.lean#L69-L98

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOddPrimePhaseConjInvariant
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WopAddLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.ThetaShift
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
variable {D : D7} {N N' : ℕ}

theorem GlobalTheory.ThetaShift.Wop_add_lattice : ∀ (D : D7) (T : Tor D) (N N' : ℕ) (Λ : AddSubgroup (VC D N N')) (p : ℕ), p.Prime → Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt T Λ → ∀ G ∈ ThSp D T Λ, ∀ x w : VC D N N', w ∈ Λ → (∃ k : ℕ, p ^ k • x ∈ Λ) → (∃ a b : ℤ, Even (a - b) ∧ Hf D T x w = (((a : ℝ) / Real.sqrt D.host.d : ℝ) : ℂ) + (b : ℂ) * Complex.I) → Wop D T p (x + w) G = Wop D T p x G := by sorry
