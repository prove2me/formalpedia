-- Prove2me | Theorems.hex_cb.hex_10.Thm_UpperTheory_V_Pa_B2_urOf
-- name    : UpperTheory.V.Pa.B2.urOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:31.016486+00:00
-- url     : https://prove2.me/theorems/cb105095-ece5-5ca6-a68d-9982538bc839
-- title:
--   B2: ur Of
-- statement:
--   The B2 construction uses the ur Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/CardKerRangeAlt.lean#L88-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/CardKerRangeAlt.lean#L88-L217

import Definitions.hex_ad.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundFromDuality
import Definitions.hex_64.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_CardKerRangeAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2

theorem UpperTheory.V.Pa.B2.urOf :
    ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (J : Subgroup G), UnrCount l G J → UrAx l J := by sorry
