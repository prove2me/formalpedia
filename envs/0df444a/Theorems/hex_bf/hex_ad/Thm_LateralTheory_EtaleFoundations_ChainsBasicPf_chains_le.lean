-- Prove2me | Theorems.hex_bf.hex_ad.Thm_LateralTheory_EtaleFoundations_ChainsBasicPf_chains_le
-- name    : LateralTheory.EtaleFoundations.ChainsBasicPf.chains_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:47:40.474301+00:00
-- url     : https://prove2.me/theorems/bfad8b51-ff05-537c-9c54-50bff1081ec3
-- title:
--   Chains Basic Pf: chains le
-- statement:
--   The Chains Basic Pf construction uses the chains le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsBasicPropertiesHold.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsBasicPropertiesHold.lean#L30-L31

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

theorem LateralTheory.EtaleFoundations.ChainsBasicPf.chains_le (E : Spc) : ((chains R).obj E).IsStrictlyLE 0 := by sorry
