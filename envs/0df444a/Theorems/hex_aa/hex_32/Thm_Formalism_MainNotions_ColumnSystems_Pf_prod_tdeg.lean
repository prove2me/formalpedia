-- Prove2me | Theorems.hex_aa.hex_32.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_tdeg
-- name    : Formalism.MainNotions.ColumnSystems.Pf.prod_tdeg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:18:56.816751+00:00
-- url     : https://prove2.me/theorems/aa325420-6142-4850-973b-e43aed2d951b
-- title:
--   Pf: prod tdeg
-- statement:
--   The Pf construction uses the prod tdeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/BFTrueDeg.lean#L174-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/BFTrueDeg.lean#L174-L217

import Definitions.hex_96.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultAt
import Definitions.hex_4e.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_WeightWLet
import Definitions.hex_eb.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFTrueDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT))

theorem Formalism.MainNotions.ColumnSystems.Pf.prod_tdeg {M : Type} [CommMonoid M] (g : ℕ → M) (hg : g 0 = 1) (b : SegBlock (segS X.TT j) X.m)
    (hk : Kept X.p X.m (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b) (ho : b.oPlus ≤ segAPlus X.TT X.aT j) :
    ∏ x : X.TT × Bool, g (tdeg C0 CE1 CE2 X j b x) =
      (∏ i : Fin (segS X.TT j), g (X.bT (segPos X.TT j i)) * g (X.aT (segPos X.TT j i))) *
        g (X.aT (segNext X.TT j)) * g (X.bT (segNext X.TT j)) := by sorry
