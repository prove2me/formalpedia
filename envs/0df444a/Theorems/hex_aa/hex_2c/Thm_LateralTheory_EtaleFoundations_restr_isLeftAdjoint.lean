-- Prove2me | Theorems.hex_aa.hex_2c.Thm_LateralTheory_EtaleFoundations_restr_isLeftAdjoint
-- name    : LateralTheory.EtaleFoundations.restr_isLeftAdjoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:33:04.553432+00:00
-- url     : https://prove2.me/theorems/aa2cead3-b3b7-5347-a200-e387ef78fb6d
-- title:
--   Etale Foundations: restr is Left Adjoint
-- statement:
--   The Etale Foundations construction uses the restr is Left Adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafRestrictScalarsFunctorExactOfAdjoints.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafRestrictScalarsFunctorExactOfAdjoints.lean#L13-L30

import Definitions.hex_ef.hex_c0.Def_Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsResolutionHomExistsOfEx
import Definitions.hex_d8.hex_52.Def_Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsFunctorExactOfAdjoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.restr_isLeftAdjoint (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) :
    (restr φ).IsLeftAdjoint := by sorry
