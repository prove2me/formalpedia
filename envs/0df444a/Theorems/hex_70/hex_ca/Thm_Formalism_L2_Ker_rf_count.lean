-- Prove2me | Theorems.hex_70.hex_ca.Thm_Formalism_L2_Ker_rf_count
-- name    : Formalism.L2.Ker.rf_count
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:58:08.350639+00:00
-- url     : https://prove2.me/theorems/70ca377c-edeb-5223-aca5-b57458eb8689
-- title:
--   Ker: rf count
-- statement:
--   The Ker construction uses the rf count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1325-L1367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1325-L1367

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

theorem Formalism.L2.Ker.rf_count (A B A₁ B₁ Λ : AddSubgroup V) (hF6 : B ⊓ (Λ ⊓ A) ≤ B₁) (h4 : Λ ⊓ A ≤ A₁)
    (h5 : ∀ r ∈ Λ ⊓ A₁, ∃ u ∈ Λ ⊓ A, u - r ∈ B₁) (SA SA₁ : Finset V) (hSA : IsReps B (Λ ⊓ A) SA) (hSA₁ : IsReps B₁ (Λ ⊓ A₁) SA₁) :
    (SA.card : ℂ) = (SA₁.card : ℂ) * ((open Classical in SA.filter (· ∈ B₁)).card : ℂ) := by sorry
