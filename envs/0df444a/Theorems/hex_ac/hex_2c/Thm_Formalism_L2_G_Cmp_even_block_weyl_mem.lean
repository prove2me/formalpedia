-- Prove2me | Theorems.hex_ac.hex_2c.Thm_Formalism_L2_G_Cmp_even_block_weyl_mem
-- name    : Formalism.L2.G.Cmp.even_block_weyl_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:14:53.932211+00:00
-- url     : https://prove2.me/theorems/ac2c6903-5e87-5740-9675-292853690434
-- title:
--   Cmp: even block weyl mem
-- statement:
--   The Cmp construction uses the even block weyl mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/EvenBlockRowActionEval.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/EvenBlockRowActionEval.lean#L32-L47

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {K : Type} [Field K] {k n : ℕ}

theorem Formalism.L2.G.Cmp.even_block_weyl_mem {O : Type} [CommRing O] [Algebra O K] (hinj : Function.Injective (algebraMap O K)) (m : ℕ)
    (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hg : IsUnit g.det)
    (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) (hF : F ∈ Dl0 O m lam (colSpan O g)) :
    ∃ f ∈ weyl O (m + 1) (m + 1) le_rfl (nuOf lam), ∀ z : Matrix (Fin (m + 1)) (Fin (m + 1)) K,
      z.det ^ lam (Fin.last m) * eval (fun x => z x.1 x.2) F =
        (g⁻¹ * z).det ^ lam (Fin.last m) * eval (fun x => (g⁻¹ * z) x.1 x.2) (map (algebraMap O K) f) := by sorry
