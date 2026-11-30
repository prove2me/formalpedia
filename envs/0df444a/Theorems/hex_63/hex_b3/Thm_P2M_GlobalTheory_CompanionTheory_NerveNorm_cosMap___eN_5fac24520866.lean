-- Prove2me | Theorems.hex_63.hex_b3.Thm_P2M_GlobalTheory_CompanionTheory_NerveNorm_cosMap___eN_5fac24520866
-- name    : P2M_GlobalTheory_CompanionTheory_NerveNorm_cosMap___eN_5fac24520866
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:09:32.405052+00:00
-- url     : https://prove2.me/theorems/63b3cbd8-3bb5-53cc-aacc-010e008f5b16
-- title:
--   P2 M Global Theory Companion Theory Nerve Norm cos Map   e N 5fac24520866: P2 M Global Theory Companion Theory Nerve Norm cos Map   e N 5fac24520866
-- statement:
--   The P2 M Global Theory Companion Theory Nerve Norm cos Map   e N 5fac24520866 construction uses the P2 M Global Theory Companion Theory Nerve Norm cos Map   e N 5fac24520866 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChainHomotopyFiniteProjector.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChainHomotopyFiniteProjector.lean#L96-L101

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_8f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainHomotopyFiniteProjector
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open AlgebraicTopology AlgebraicTopology.DoldKan Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NerveNorm
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)

theorem P2M_GlobalTheory_CompanionTheory_NerveNorm_cosMap___eN_5fac24520866 (n : ℕ) (i : Fin (n + 1)) :
    cosMap F (SimplexCategory.σ i) ∘ₗ eN F (n + 1) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«NerveNorm».«cosMap_σ_eN» := P2M_GlobalTheory_CompanionTheory_NerveNorm_cosMap___eN_5fac24520866
