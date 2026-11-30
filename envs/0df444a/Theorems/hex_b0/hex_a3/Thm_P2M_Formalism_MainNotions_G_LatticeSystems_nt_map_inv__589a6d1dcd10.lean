-- Prove2me | Theorems.hex_b0.hex_a3.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_nt_map_inv__589a6d1dcd10
-- name    : P2M_Formalism_MainNotions_G_LatticeSystems_nt_map_inv__589a6d1dcd10
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:09:52.005058+00:00
-- url     : https://prove2.me/theorems/b0a3cef6-805b-4070-9317-2a340202d707
-- title:
--   P2 M Formalism Main Notions G Lattice Systems nt map inv  589a6d1dcd10: P2 M Formalism Main Notions G Lattice Systems nt map inv  589a6d1dcd10
-- statement:
--   The P2 M Formalism Main Notions G Lattice Systems nt map inv  589a6d1dcd10 construction uses the P2 M Formalism Main Notions G Lattice Systems nt map inv  589a6d1dcd10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1118-L1122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1118-L1122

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
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem P2M_Formalism_MainNotions_G_LatticeSystems_nt_map_inv__589a6d1dcd10 (g : GL (Fin k) Qq) (A : Submodule W (Fin k → Qq)) :
    (A.map (nt_phi W g⁻¹)).map (nt_phi W g) = A := by sorry

alias «Formalism».«MainNotions».«G».«LatticeSystems».«nt_map_inv'» := P2M_Formalism_MainNotions_G_LatticeSystems_nt_map_inv__589a6d1dcd10
