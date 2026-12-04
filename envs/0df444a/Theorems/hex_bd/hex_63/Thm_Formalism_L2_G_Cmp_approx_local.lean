-- Prove2me | Theorems.hex_bd.hex_63.Thm_Formalism_L2_G_Cmp_approx_local
-- name    : Formalism.L2.G.Cmp.approx_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:14:51.946714+00:00
-- url     : https://prove2.me/theorems/bd637cbe-4513-58af-b01c-ae63e9b8d354
-- title:
--   Cmp: approx local
-- statement:
--   The Cmp construction uses the approx local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanOfWeak.lean#L69-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanOfWeak.lean#L69-L91

import Definitions.hex_3a.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfE
import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
variable {W Qq : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
  [IsFractionRing W Qq] {k : ℕ}

theorem Formalism.L2.G.Cmp.approx_local (π : W) (hπ : Irreducible π) (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) :
    ∃ N : ℕ, ∀ N', N ≤ N' → ∀ (A : Matrix (Fin k) (Fin k) Qq) (C : Matrix (Fin k) (Fin k) W),
      A = g + algebraMap W Qq π ^ N' • C.map (algebraMap W Qq) → colSpan W A = colSpan W g ∧ IsUnit A.det := by sorry
