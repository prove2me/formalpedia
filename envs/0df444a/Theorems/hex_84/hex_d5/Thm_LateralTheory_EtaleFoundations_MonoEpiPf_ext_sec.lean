-- Prove2me | Theorems.hex_84.hex_d5.Thm_LateralTheory_EtaleFoundations_MonoEpiPf_ext_sec
-- name    : LateralTheory.EtaleFoundations.MonoEpiPf.ext_sec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:03.077128+00:00
-- url     : https://prove2.me/theorems/84d524b5-7d83-5b84-aaf7-21eba91a621c
-- title:
--   Mono Epi Pf: ext sec
-- statement:
--   The Mono Epi Pf construction uses the ext sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafMonoEpiIffSectionsOfSeparation.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafMonoEpiIffSectionsOfSeparation.lean#L66-L71

import Definitions.hex_c4.hex_5d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiSectionCriteria
import Definitions.hex_38.hex_7e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiIffSectionsOfSeparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.MonoEpiPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.MonoEpiPf.ext_sec {F G : Shv R} (φ ψ : F ⟶ G)
    (h : ∀ U (a : Sec F U), Sec.map φ a = Sec.map ψ a) : φ = ψ := by sorry
