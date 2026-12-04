-- Prove2me | Theorems.hex_7f.hex_b7.Thm_Formalism_L2_Ker_rf_crit
-- name    : Formalism.L2.Ker.rf_crit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:46:03.908445+00:00
-- url     : https://prove2.me/theorems/7fb7b07d-4f58-5d60-97ab-c1edd393b649
-- title:
--   Ker: rf crit
-- statement:
--   The Ker construction uses the rf crit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1273-L1282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1273-L1282

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.Ker.rf_crit (H : Sesq V) (hH : IsHerm H) (α : V → ℂ) (A B B₁ : AddSubgroup V) (hB : IsSemiChar H B α) (hB₁ : IsSelfDual H B₁)
    (h2 : B₁ ≤ (A ⊓ B₁) ⊔ (B ⊓ B₁)) {y : V} (hy : y ∈ B) (ho : ∀ t ∈ A ⊓ B₁, ∃ m : ℤ, altE H t y = (m : ℝ)) : y ∈ B₁ := by sorry
