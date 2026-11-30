-- Prove2me | Theorems.hex_87.hex_76.Thm_LateralTheory_EtaleFoundations_t_pa_precomp_of
-- name    : LateralTheory.EtaleFoundations.t_pa_precomp_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:52.760631+00:00
-- url     : https://prove2.me/theorems/877672ea-d902-5818-b2fb-71bfd27a1b03
-- title:
--   Etale Foundations: t pa precomp of
-- statement:
--   The Etale Foundations construction uses the t pa precomp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPaPrecompPf.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPaPrecompPf.lean#L15-L27

import Definitions.hex_42.hex_c5.Def_Development_EtaleCohomology_TateTwists_TPairAssocPf
import Definitions.hex_ba.hex_ca.Def_Development_EtaleCohomology_TateTwists_TPaPrecompPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.t_pa_precomp_of : t_pa_precomp := by sorry
