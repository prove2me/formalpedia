-- Prove2me | Theorems.hex_90.hex_de.Thm_Formalism_MainNotions_TestSideCounting_Lin_OpCl
-- name    : Formalism.MainNotions.TestSideCounting.Lin_OpCl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:43:07.137482+00:00
-- url     : https://prove2.me/theorems/90de48e7-0d71-595f-9577-329a7a7fb8b2
-- title:
--   Test Side Counting: Lin Op Cl
-- statement:
--   The Test Side Counting construction uses the Lin Op Cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/WspanLeOpCl.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/WspanLeOpCl.lean#L71-L82

import Definitions.hex_8e.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestNDOfAdm
import Definitions.hex_17.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_WspanLeOpCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (Lin)
variable {R : Type} [CommRing R] {n' k : ℕ}

theorem Formalism.MainNotions.TestSideCounting.Lin_OpCl (N N' : Fin n' → Matrix (Fin k) (Fin k) R) (h : ∀ s, N s * N' s = 1) (TT : Finset (Fin n')) (c : ℕ)
    (M M' : Submodule R (MvPolynomial (Fin n' × Fin k) R)) (hM : ∀ f ∈ M, Lin N f ∈ M') :
    ∀ f ∈ OpCl TT c M, Lin N f ∈ OpCl TT c M' := by sorry
