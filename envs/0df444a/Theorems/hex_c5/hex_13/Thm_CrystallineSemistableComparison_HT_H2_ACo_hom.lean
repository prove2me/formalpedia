-- Prove2me | Theorems.hex_c5.hex_13.Thm_CrystallineSemistableComparison_HT_H2_ACo_hom
-- name    : CrystallineSemistableComparison.HT.H2.ACo.hom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:26:51.457619+00:00
-- url     : https://prove2.me/theorems/c513d06f-e4a8-4bdb-aa6f-7311ce4e38d6
-- title:
--   ACo: hom
-- statement:
--   The ACo construction uses the hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/Same.lean#L23-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/Same.lean#L23-L41

import Mathlib
import Definitions.hex_da.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Module
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.H2
variable {K B B' E : Type} [Field K] [CommRing B] [CommRing B'] [CommRing E] [Algebra K B] [Algebra K B']
  {V V' V'' : ℕ → Type 1} [∀ a, AddCommGroup (V a)] [∀ a, Module K (V a)] [∀ a, AddCommGroup (V' a)] [∀ a, Module K (V' a)]
  [∀ a, AddCommGroup (V'' a)] [∀ a, Module K (V'' a)]
  {W : Type 1} [AddCommGroup W] [Module B W]

theorem CrystallineSemistableComparison.HT.H2.ACo.hom {W' : Type 1} [AddCommGroup W'] [Module B' W'] {θ : B →+* E} {θ' : B' →+* E}
    {μ : ∀ a, V a →ₛₗ[algebraMap K B] W} {μ' : ∀ a, V' a →ₛₗ[algebraMap K B'] W'} {r r' : ℕ}
    {co : W →+ ∀ a, Dual K (V a) →+ E} {co' : W' →+ ∀ a, Dual K (V' a) →+ E} (h : ACo θ μ r co) (h' : ACo θ' μ' r' co')
    (hr : r ≤ r') {sB : B →+* B'} (sC : E →+* E) (hθ : ∀ b, θ' (sB b) = sC (θ b))
    (ho : ∀ k : K, sB (algebraMap K B k) = algebraMap K B' k) (f : W →ₛₗ[sB] W') (p : ∀ a, V a →ₗ[K] V' a) (u : ℕ → B')
    (hμ : ∀ a ≤ r, ∀ y, f (μ a y) = u a • μ' a (p a y)) (w : W) (a : ℕ) (φ : Dual K (V' a)) :
    co' (f w) a φ = θ' (u a) * sC (co w a (φ ∘ₗ p a)) := by sorry
