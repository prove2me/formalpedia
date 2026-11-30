-- Prove2me | Theorems.hex_d6.hex_1a.Thm_Formalism_RepresentationBoundsCohomology_N2_geom_nat
-- name    : Formalism.RepresentationBoundsCohomology.N2.geom_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:29:17.928996+00:00
-- url     : https://prove2.me/theorems/d61aa375-79ce-437a-840a-3daf8202b6d8
-- title:
--   N2: geom nat
-- statement:
--   The N2 construction uses the geom nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/ResidueSeriesExpansionHolds.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/ResidueSeriesExpansionHolds.lean#L67-L75

import Definitions.hex_ab.hex_37.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueQuotientHolds
import Definitions.hex_0e.hex_9e.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueSeriesExpansionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2

theorem Formalism.RepresentationBoundsCohomology.N2.geom_nat (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : ℕ) :
    (∑ k ∈ Finset.range j, (ℓ - 1) * ℓ ^ k) + 1 = ℓ ^ j := by sorry
