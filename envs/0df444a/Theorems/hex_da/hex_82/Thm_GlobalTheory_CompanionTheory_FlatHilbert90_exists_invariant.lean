-- Prove2me | Theorems.hex_da.hex_82.Thm_GlobalTheory_CompanionTheory_FlatHilbert90_exists_invariant
-- name    : GlobalTheory.CompanionTheory.FlatHilbert90.exists_invariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:25:12.132169+00:00
-- url     : https://prove2.me/theorems/da8270a6-bdb1-5196-a05d-92877092d9a6
-- title:
--   Flat Hilbert90: exists invariant
-- statement:
--   The Flat Hilbert90 construction uses the exists invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/AppTopCompApply.lean#L67-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/AppTopCompApply.lean#L67-L136

import Mathlib
import Definitions.hex_71.hex_76.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_ObstructionLift
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_f9.hex_44.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AppTopCompApply
import Theorems.hex_37.hex_0d.Thm_GlobalTheory_TorusQuotientGlue_exists_invariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlatHilbert90
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem GlobalTheory.CompanionTheory.FlatHilbert90.exists_invariant [Module.Flat A B] (u w : B ⊗[A] B) (huw : u * w = 1)
    (hc : ∀ (C : Type) [CommRing C] [Algebra A C] (α β γ : B →ₐ[A] C),
      pr α γ u = pr α β u * pr β γ u)
    (q : Ideal B) (hq : q ≠ ⊤) :
    ∃ n : B, n ∉ q ∧ n ⊗ₜ[A] (1 : B) = u * ((1 : B) ⊗ₜ[A] n) := by sorry
