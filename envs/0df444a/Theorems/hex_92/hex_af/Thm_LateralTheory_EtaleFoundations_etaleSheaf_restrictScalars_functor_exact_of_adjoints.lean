-- Prove2me | Theorems.hex_92.hex_af.Thm_LateralTheory_EtaleFoundations_etaleSheaf_restrictScalars_functor_exact_of_adjoints
-- name    : LateralTheory.EtaleFoundations.etaleSheaf_restrictScalars_functor_exact_of_adjoints
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:33:18.599373+00:00
-- url     : https://prove2.me/theorems/92af2106-503d-4d50-b134-48ecd5cb8b04
-- title:
--   Etale Foundations: etale Sheaf restrict Scalars functor exact of adjoints
-- statement:
--   The Etale Foundations construction uses the etale Sheaf restrict Scalars functor exact of adjoints property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafRestrictScalarsFunctorExactOfAdjoints.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafRestrictScalarsFunctorExactOfAdjoints.lean#L32-L36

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

theorem LateralTheory.EtaleFoundations.etaleSheaf_restrictScalars_functor_exact_of_adjoints : EtaleSheafRestrictScalarsFunctorExact := by sorry
