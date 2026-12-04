-- Prove2me | Theorems.hex_9a.hex_e1.Thm_Formalism_L2_G_RelativeIndexFlags_Core_nAt_map_inv
-- name    : Formalism.L2.G.RelativeIndexFlags.Core.nAt_map_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:08:32.2631+00:00
-- url     : https://prove2.me/theorems/9ae164c7-fd6e-542b-aa92-96dbf18ecb9e
-- title:
--   Core: n At map inv
-- statement:
--   The Core construction uses the n At map inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/RowActWeylMemDescentLattice.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/RowActWeylMemDescentLattice.lean#L120-L122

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
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) {Tau : Type} [Fintype Tau] {n : ℕ} {LL : Type} [Field LL]
  (h : P.m + 1 = n) (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (N : Tau → GL (Fin n) LL)

theorem Formalism.L2.G.RelativeIndexFlags.Core.nAt_map_inv {R : Type} [Field R] (φ : LL →+* R) (v : Fin P.nV) (s : Fin (P.n' v)) :
    ((nAt P h pos N v s).map φ)⁻¹ = (niAt P h pos N v s).map φ := by sorry
