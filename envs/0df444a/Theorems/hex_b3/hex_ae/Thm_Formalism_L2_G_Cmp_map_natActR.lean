-- Prove2me | Theorems.hex_b3.hex_ae.Thm_Formalism_L2_G_Cmp_map_natActR
-- name    : Formalism.L2.G.Cmp.map_natActR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:25:25.859198+00:00
-- url     : https://prove2.me/theorems/b3ae3737-c33f-54c9-aa27-5cbd05464f44
-- title:
--   Cmp: map nat Act R
-- statement:
--   The Cmp construction uses the map nat Act R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MapNatActR.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MapNatActR.lean#L48-L55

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

theorem Formalism.L2.G.Cmp.map_natActR [Field R] [Field S] (f : R →+* S) (g : ∀ v, Fin (P.n' v) → GL (Fin (P.m + 1)) R) (Q : XR P R) :
    MvPolynomial.map f (natActR P R g Q) =
      natActR P S (fun v s => Matrix.GeneralLinearGroup.map f (g v s)) (MvPolynomial.map f Q) := by sorry
