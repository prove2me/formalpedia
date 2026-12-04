-- Prove2me | Theorems.hex_d7.hex_9b.Thm_GlobalTheory_HolDict_BorelK_inner_dRep
-- name    : GlobalTheory.HolDict.BorelK.inner_dRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:55:41.65558+00:00
-- url     : https://prove2.me/theorems/d79b162c-ff7f-5944-ad4b-47199a80ccae
-- title:
--   Borel K: inner d Rep
-- statement:
--   The Borel K construction uses the inner d Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtremalLowestKtypeKilledByCompactRoots.lean#L158-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtremalLowestKtypeKilledByCompactRoots.lean#L158-L170

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalLowestKtypeKilledByCompactRoots
import Theorems.hex_f8.hex_5b.Thm_GlobalTheory_SmVec_inner_dRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BorelK
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Mt n → (H →L[ℂ] H)}

theorem GlobalTheory.HolDict.BorelK.inner_dRep {S : Submodule ℂ H} (hS : IsKStableOn ε σ S) {w v : H} (hw : ∀ x ∈ S, ⟪w, x⟫_ℂ = 0) (hv : v ∈ S)
    {X : Mt n} (h1 : Xᴴ = -X) (h2 : Commute X (Formalism.REAL.Jm ε)) : ⟪w, dRep σ X v⟫_ℂ = 0 := by sorry
