-- Prove2me | Theorems.hex_85.hex_d4.Thm_ReciprocityTheory_PGsh_Up_nbAct_mul
-- name    : ReciprocityTheory.PGsh.Up.nbAct_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:09:25.966807+00:00
-- url     : https://prove2.me/theorems/85d4d3fe-4678-5156-8714-2e66984ab821
-- title:
--   Up: nb Act mul
-- statement:
--   The Up construction uses the nb Act mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/AvgFZero.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/AvgFZero.lean#L33-L36

import Definitions.hex_38.hex_39.Def_ReciprocityTheory_DualLattices_ExistsReductionOfCoordinateCombination
import Definitions.hex_fd.hex_8e.Def_ReciprocityTheory_DualLattices_AvgFZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {C : Type} [Field C] {v : Valuation C NNReal} {R : Type}
  [CommRing R] [Algebra R C] [Algebra ℤ_[p] R] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
  {σ : O ≃ₐ[ℤ_[p]] O} {cp : R}
variable {G : Type} [CommGroup G] [Fintype G] (β : G → O)

theorem ReciprocityTheory.PGsh.Up.nbAct_mul {H : HodgeTateDatum p g v R O σ cp}
    (hmul : ∀ γ γ', H.ρ (β (γ * γ')) = H.ρ (β γ) * H.ρ (β γ')) (γ δ : G) (y : Nb p g) :
    nbAct H (β (γ * δ)) y = nbAct H (β γ) (nbAct H (β δ) y) := by sorry
