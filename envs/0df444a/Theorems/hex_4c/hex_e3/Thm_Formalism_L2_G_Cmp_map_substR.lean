-- Prove2me | Theorems.hex_4c.hex_e3.Thm_Formalism_L2_G_Cmp_map_substR
-- name    : Formalism.L2.G.Cmp.map_substR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:43:01.604924+00:00
-- url     : https://prove2.me/theorems/4ce388b7-e728-5cb8-88dd-d1a2b65f7b0e
-- title:
--   Cmp: map subst R
-- statement:
--   The Cmp construction uses the map subst R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MapNatActR.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MapNatActR.lean#L38-L46

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_ef.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MapNatActR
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
open Formalism.MainNotions.G Formalism.L2.Forms MvPolynomial Matrix
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
variable {R S : Type}

theorem Formalism.L2.G.Cmp.map_substR [CommRing R] [CommRing S] (f : R →+* S)
    (G : ∀ v, Fin (P.n' v) → Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) R) (Q : XR P R) :
    MvPolynomial.map f (substR P R G Q) = substR P S (fun v s => (G v s).map f) (MvPolynomial.map f Q) := by sorry
