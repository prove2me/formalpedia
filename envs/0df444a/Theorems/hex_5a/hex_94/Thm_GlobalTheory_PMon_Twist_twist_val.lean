-- Prove2me | Theorems.hex_5a.hex_94.Thm_GlobalTheory_PMon_Twist_twist_val
-- name    : GlobalTheory.PMon.Twist.twist_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:53:45.580155+00:00
-- url     : https://prove2.me/theorems/5a9470ef-6815-54bd-895a-5d5231b19b64
-- title:
--   Twist: twist val
-- statement:
--   The Twist construction uses the twist val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScalGLCommute.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScalGLCommute.lean#L37-L40

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_d5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScalGLCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Twist
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.PMon.Twist.twist_val {K K' : FinExt l} (hK : K.1 ≤ K'.1) (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)) (χ : ↥(GK K') →* (↥(MaximalUnramifiedExtension l))ˣ)
    (a : ℤ) (g : ↥(GK K')) : (twist hK ρ χ a g : Matrix n n ↥(MaximalUnramifiedExtension l)) =
      (((χ g ^ a : (↥(MaximalUnramifiedExtension l))ˣ)) : ↥(MaximalUnramifiedExtension l)) • (ρ ⟨g, GK_le hK g.2⟩ : Matrix n n ↥(MaximalUnramifiedExtension l)) := by sorry
