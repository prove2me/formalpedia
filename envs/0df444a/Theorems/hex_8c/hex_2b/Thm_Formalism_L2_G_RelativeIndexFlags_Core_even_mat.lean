-- Prove2me | Theorems.hex_8c.hex_2b.Thm_Formalism_L2_G_RelativeIndexFlags_Core_even_mat
-- name    : Formalism.L2.G.RelativeIndexFlags.Core.even_mat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:23.906845+00:00
-- url     : https://prove2.me/theorems/8c2b12c2-7de3-5218-bbc3-b5734f01b722
-- title:
--   Core: even mat
-- statement:
--   The Core construction uses the even mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/WeylLatticeDescentOfIntegralModels.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/WeylLatticeDescentOfIntegralModels.lean#L105-L113

import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Definitions.hex_69.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_CoreDesc
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_bf.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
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
  (P : Places p O Kf) {Tau : Type} [Fintype Tau] {LL : Type} [Field LL]
  (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (lam : Tau → DomWeight (P.m + 1))
  (M N : Tau → GL (Fin (P.m + 1)) LL) (embLL : LL →+* ℂ)

theorem Formalism.L2.G.RelativeIndexFlags.Core.even_mat (v : Fin P.nV) (s : Fin (P.n' v)) (hs : Even s.val)
    (y : Tau → Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ) :
    (niAt P rfl pos N v s).map embLL * zAt P rfl pos (mcOf M embLL) y v s =
      kcOf M N embLL (pos ⟨v, s⟩) * y (pos ⟨v, s⟩) := by sorry
