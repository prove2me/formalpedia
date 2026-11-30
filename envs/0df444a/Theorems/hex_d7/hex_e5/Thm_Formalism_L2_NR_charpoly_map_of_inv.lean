-- Prove2me | Theorems.hex_d7.hex_e5.Thm_Formalism_L2_NR_charpoly_map_of_inv
-- name    : Formalism.L2.NR.charpoly_map_of_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:37:09.884136+00:00
-- url     : https://prove2.me/theorems/d7e53d0b-b9c9-5157-909f-b77112e97f08
-- title:
--   NR: charpoly map of inv
-- statement:
--   The NR construction uses the charpoly map of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ValLeOneOfIsIntegral.lean#L136-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ValLeOneOfIsIntegral.lean#L136-L149

import Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d5.hex_87.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ValLeOneOfIsIntegral
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.NR
variable {K : Type} [Field K]

theorem Formalism.L2.NR.charpoly_map_of_inv {L : Type} [Field L] {n : ℕ} (f : K →+* L) (g : GL (Fin n) K) (s : Multiset L)
    (hs : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).charpoly.map f = (s.map fun μ => X - C μ).prod) :
    ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).charpoly.map f = (s.map fun μ => X - C μ⁻¹).prod := by sorry
