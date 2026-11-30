-- Prove2me | Theorems.hex_d0.hex_b4.Thm_LateralTheory_EtaleFoundations_MonoEpiPf_mono_iff_inj
-- name    : LateralTheory.EtaleFoundations.MonoEpiPf.mono_iff_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:21:50.219236+00:00
-- url     : https://prove2.me/theorems/d0b4dd31-cc37-59a4-a964-64b2fd59b0b8
-- title:
--   Mono Epi Pf: mono iff inj
-- statement:
--   The Mono Epi Pf construction uses the mono iff inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafMonoEpiIffSectionsOfSeparation.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafMonoEpiIffSectionsOfSeparation.lean#L22-L35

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

theorem LateralTheory.EtaleFoundations.MonoEpiPf.mono_iff_inj {F G : Shv R} (φ : F ⟶ G) :
    Mono φ ↔ ∀ U, Function.Injective (Sec.map φ (U := U)) := by sorry
