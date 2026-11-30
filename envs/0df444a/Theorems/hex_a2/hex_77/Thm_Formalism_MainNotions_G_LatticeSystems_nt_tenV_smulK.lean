-- Prove2me | Theorems.hex_a2.hex_77.Thm_Formalism_MainNotions_G_LatticeSystems_nt_tenV_smulK
-- name    : Formalism.MainNotions.G.LatticeSystems.nt_tenV_smulK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:07:16.792214+00:00
-- url     : https://prove2.me/theorems/a277b4de-0fe5-5fa9-86ab-308d27ae7a8f
-- title:
--   Lattice Systems: nt ten V smul K
-- statement:
--   The Lattice Systems construction uses the nt ten V smul K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L977-L1015
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L977-L1015

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.nt_tenV_smulK (G : GAtP p) (v : Fin G.P.nV) (c : G.Kf)
    (M M' : ∀ u, Submodule G.O (MvPolynomial (Fin (G.P.n' u) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) G.Kf))
    (hv : ∀ x ∈ M v, c • x ∈ M' v) (hu : ∀ u, u ≠ v → M u ≤ M' u) (X : G.P.Xsp) (hX : X ∈ G.P.tenV M) :
    c • X ∈ G.P.tenV M' := by sorry
