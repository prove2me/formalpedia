-- Prove2me | Theorems.hex_5a.hex_82.Thm_Formalism_L2_G_Cmp_gMap_std_eq_iff
-- name    : Formalism.L2.G.Cmp.gMap_std_eq_iff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:21:09.734297+00:00
-- url     : https://prove2.me/theorems/5a82d42a-a3a3-4cd9-a4c6-2474f25cf47e
-- title:
--   Cmp: g Map std eq iff
-- statement:
--   The Cmp construction uses the g Map std eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ClsLat.lean#L131-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ClsLat.lean#L131-L139

import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_ae.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Matrix
variable (W : Type) {Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem Formalism.L2.G.Cmp.gMap_std_eq_iff (g h : GL (Fin k) Qq) :
    gMap W g (stdL W) = gMap W h (stdL W) ↔ h⁻¹ * g ∈ stabStd (k := k) (Qq := Qq) W := by sorry
