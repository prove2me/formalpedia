-- Prove2me | Theorems.hex_92.hex_ca.Thm_GlobalTheory_JumpDescent_map_mem_FilV
-- name    : GlobalTheory.JumpDescent.map_mem_FilV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:21:22.494382+00:00
-- url     : https://prove2.me/theorems/92cad479-969e-5ce5-94e1-64f278194330
-- title:
--   Jump Descent: map mem Fil V
-- statement:
--   The Jump Descent construction uses the map mem Fil V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeRhamJumpDescent.lean#L81-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeRhamJumpDescent.lean#L81-L89

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpDescent
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]

theorem GlobalTheory.JumpDescent.map_mem_FilV (K K' : FinExt l) (a : ℤ) (f : V →ₗ[LL] V) (g : P.R.BdR →ₗ[ℚ_[l]] P.R.BdR)
    (hg : ∀ b ∈ (P.PD K).Fil a, g b ∈ (P.PD K').Fil a) (x : V ⊗[ℚ_[l]] P.R.BdR)
    (hx : x ∈ FilV (P.PD K) (LL := LL) (V := V) a) :
    AlgebraTensorModule.map f g x ∈ FilV (P.PD K') (LL := LL) (V := V) a := by sorry
