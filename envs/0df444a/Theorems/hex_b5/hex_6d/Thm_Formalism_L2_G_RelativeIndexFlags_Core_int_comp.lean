-- Prove2me | Theorems.hex_b5.hex_6d.Thm_Formalism_L2_G_RelativeIndexFlags_Core_int_comp
-- name    : Formalism.L2.G.RelativeIndexFlags.Core.int_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:45:18.092148+00:00
-- url     : https://prove2.me/theorems/b56d2ec7-2878-5d63-b714-0f9efc7652ad
-- title:
--   Core: int comp
-- statement:
--   The Core construction uses the int comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/RowActWeylMemDescentLattice.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/RowActWeylMemDescentLattice.lean#L13-L14

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c2.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylEqSpanInt
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags

theorem Formalism.L2.G.RelativeIndexFlags.Core.int_comp {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    φ.comp (Int.castRingHom A) = Int.castRingHom B := by sorry
