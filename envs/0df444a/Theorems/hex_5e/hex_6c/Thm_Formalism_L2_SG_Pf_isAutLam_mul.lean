-- Prove2me | Theorems.hex_5e.hex_6c.Thm_Formalism_L2_SG_Pf_isAutLam_mul
-- name    : Formalism.L2.SG.Pf.isAutLam_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:06:18.872451+00:00
-- url     : https://prove2.me/theorems/5e6c9267-7ccd-47fd-85e3-0d0eb153a38c
-- title:
--   Pf: is Aut Lam mul
-- statement:
--   The Pf construction uses the is Aut Lam mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L48-L55

import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.Pf.isAutLam_mul {Λ : Submodule (𝓞 E) S.V} {g h : S.V ≃ₗ[E] S.V} (hg : IsAutLam S Λ g)
    (hh : IsAutLam S Λ h) : IsAutLam S Λ (g * h) := by sorry
