-- Prove2me | Theorems.hex_50.hex_f9.Thm_P2M_GlobalTheory_TateFree_zpow_pow_comm__d0cee0e65633
-- name    : P2M_GlobalTheory_TateFree_zpow_pow_comm__d0cee0e65633
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:30:10.664426+00:00
-- url     : https://prove2.me/theorems/50f9ad61-a47f-5eaf-8e1b-ff9396f0970e
-- title:
--   P2 M Global Theory Tate Free zpow pow comm  d0cee0e65633: P2 M Global Theory Tate Free zpow pow comm  d0cee0e65633
-- statement:
--   The P2 M Global Theory Tate Free zpow pow comm  d0cee0e65633 construction uses the P2 M Global Theory Tate Free zpow pow comm  d0cee0e65633 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeFiniteFinrank.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeFiniteFinrank.lean#L27-L28

import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_fc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeFiniteFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateFree
open GlobalTheory.PDiv
variable {M : Type} [CommGroup M] {l : ℕ} [Fact l.Prime] {r : ℕ}

theorem P2M_GlobalTheory_TateFree_zpow_pow_comm__d0cee0e65633 (a : M) (k : ℤ) (m : ℕ) : (a ^ k) ^ m = (a ^ m) ^ k := by sorry

alias «GlobalTheory».«TateFree».«zpow_pow_comm'» := P2M_GlobalTheory_TateFree_zpow_pow_comm__d0cee0e65633
