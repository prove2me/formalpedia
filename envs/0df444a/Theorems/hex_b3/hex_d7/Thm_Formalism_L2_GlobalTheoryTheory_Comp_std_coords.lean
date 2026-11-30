-- Prove2me | Theorems.hex_b3.hex_d7.Thm_Formalism_L2_GlobalTheoryTheory_Comp_std_coords
-- name    : Formalism.L2.GlobalTheoryTheory.Comp.std_coords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:37:43.862249+00:00
-- url     : https://prove2.me/theorems/b3d7ebaa-8b53-5008-9fb3-8fa3b44e2acf
-- title:
--   Comp: std coords
-- statement:
--   The Comp construction uses the std coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfHermitian.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfHermitian.lean#L20-L37

import Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F

theorem Formalism.L2.GlobalTheoryTheory.Comp.std_coords (S : HSpace E) (hS : IsStd S) (N : ℕ) (hN : S.rank = N) :
    ∃ co : S.V ≃ₗ[E] (Fin N → E), ∀ x y, stdH E N (co x) (co y) = S.hT x y := by sorry
