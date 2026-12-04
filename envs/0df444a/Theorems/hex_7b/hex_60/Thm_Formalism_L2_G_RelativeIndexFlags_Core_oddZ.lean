-- Prove2me | Theorems.hex_7b.hex_60.Thm_Formalism_L2_G_RelativeIndexFlags_Core_oddZ
-- name    : Formalism.L2.G.RelativeIndexFlags.Core.oddZ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:35.532198+00:00
-- url     : https://prove2.me/theorems/7b60584d-675d-534c-bba1-e4e22df0f2db
-- title:
--   Core: odd Z
-- statement:
--   The Core construction uses the odd Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/WeylLatticeDescentOfIntegralModels.lean#L21-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/WeylLatticeDescentOfIntegralModels.lean#L21-L54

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

theorem Formalism.L2.G.RelativeIndexFlags.Core.oddZ (m : ℕ) (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam) (hodd : OddFact (K := ℂ) ℤ m lam) :
    (∀ f ∈ weyl ℤ (m + 1) (m + 1) le_rfl (nuOf (lamStar lam)),
      ∃ ft ∈ weyl ℤ (m + 1) (m + 1) le_rfl (nuOf lam), OddId lam ft f) ∧
    (∀ ft ∈ weyl ℤ (m + 1) (m + 1) le_rfl (nuOf lam),
      ∃ f ∈ weyl ℤ (m + 1) (m + 1) le_rfl (nuOf (lamStar lam)), OddId lam ft f) := by sorry
