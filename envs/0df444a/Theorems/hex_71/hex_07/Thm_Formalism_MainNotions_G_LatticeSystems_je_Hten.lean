-- Prove2me | Theorems.hex_71.hex_07.Thm_Formalism_MainNotions_G_LatticeSystems_je_Hten
-- name    : Formalism.MainNotions.G.LatticeSystems.je_Hten
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:16.920126+00:00
-- url     : https://prove2.me/theorems/7107fdf1-dcaa-5093-aa20-ca9a5d50b045
-- title:
--   Lattice Systems: je Hten
-- statement:
--   The Lattice Systems construction uses the je Hten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2939-L2958
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2939-L2958

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0

theorem Formalism.MainNotions.G.LatticeSystems.je_Hten {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] (hI : H0IndepOfBasis O Kf) {n' m : ℕ}
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (hdom : ∀ s, Antitone (lamAt lam0 s))
    (g h : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : ∀ s, IsUnit (g s).det)
    (hh : ∀ s, IsUnit (h s).det) (z : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)
    (hz : z ∈ Hten O lam0 (fun s => colSpan O (h s))) :
    je_rho Kf lam0 g z ∈ Hten O lam0 (fun s => colSpan O (g s * h s)) := by sorry
