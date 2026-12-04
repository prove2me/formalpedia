-- Prove2me | Theorems.hex_a1.hex_95.Thm_Formalism_L2_G_RelativeIndexFlags_Core_rowAct_weyl_mem_descentLattice
-- name    : Formalism.L2.G.RelativeIndexFlags.Core.rowAct_weyl_mem_descentLattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:09:33.017025+00:00
-- url     : https://prove2.me/theorems/a19583ca-2061-564e-a539-db7a7ec0a27a
-- title:
--   Core: row Act weyl mem descent Lattice
-- statement:
--   The Core construction uses the row Act weyl mem descent Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/RowActWeylMemDescentLattice.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/RowActWeylMemDescentLattice.lean#L57-L64

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c2.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylEqSpanInt
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.G.RelativeIndexFlags.Core.rowAct_weyl_mem_descentLattice {O K : Type} [CommRing O] [Field K] [Algebra O K] (hinj : Function.Injective (algebraMap O K)) (m : ℕ)
    (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hg : IsUnit g.det)
    (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) O) (hf : f ∈ weyl O (m + 1) (m + 1) le_rfl (nuOf lam)) :
    (g.det ^ (-(lam (Fin.last m)))) • rowAct K g⁻¹ (map (algebraMap O K) f) ∈ Dl0 O m lam (colSpan O g) := by sorry
