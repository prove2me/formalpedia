-- Prove2me | Theorems.hex_95.hex_84.Thm_LateralTheory_EtaleFoundations_ChainsBasicPf_chainsN_d
-- name    : LateralTheory.EtaleFoundations.ChainsBasicPf.chainsN_d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:49:11.546343+00:00
-- url     : https://prove2.me/theorems/95846ccf-1c95-5b62-84b6-d3370e3e9bd2
-- title:
--   Chains Basic Pf: chains N d
-- statement:
--   The Chains Basic Pf construction uses the chains N d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsBasicPropertiesHold.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsBasicPropertiesHold.lean#L9-L11

import Definitions.hex_f2.hex_29.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsFreeDescription
import Definitions.hex_0d.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsBasicPropertiesHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ChainsBasicPf
variable (R : Type) [CommRing R]

theorem LateralTheory.EtaleFoundations.ChainsBasicPf.chainsN_d (E : Spc) (p : ℕ) :
    ((chainsN R).obj E).d (p + 1) p = ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • (free R).map (E.δ i) := by sorry
