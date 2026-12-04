-- Prove2me | Theorems.hex_9e.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestB_algCoef_Iop
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB.algCoef_Iop
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:50:51.27332+00:00
-- url     : https://prove2.me/theorems/9ec188f2-83db-5211-89d1-a17a98c6400d
-- title:
--   Rest B: alg Coef Iop
-- statement:
--   The Rest B construction uses the alg Coef Iop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsIntegralOfMemQbar.lean#L90-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsIntegralOfMemQbar.lean#L90-L101

import Mathlib
import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkEquationAllPlaces
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB.algCoef_Iop (T : Tor D) (La₁ La₂ : AddSubgroup (VC D N N')) [Finite (La₂ ⧸ La₁.addSubgroupOf La₂)]
    (G : VC D N N' → ℂ) (hG : ∀ m : ℕ, ContDiff ℂ m G) (hA : ∀ x ∈ La₂, AlgCoef D (U D T x G)) :
    AlgCoef D (Iop D T La₁ La₂ G) := by sorry
