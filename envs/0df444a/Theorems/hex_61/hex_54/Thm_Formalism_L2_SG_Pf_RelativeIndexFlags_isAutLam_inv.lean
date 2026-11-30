-- Prove2me | Theorems.hex_61.hex_54.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_isAutLam_inv
-- name    : Formalism.L2.SG.Pf.RelativeIndexFlags.isAutLam_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:49:36.912803+00:00
-- url     : https://prove2.me/theorems/6154dcec-2593-59c3-88f6-231d7e7d2bfe
-- title:
--   Relative Index Flags: is Aut Lam inv
-- statement:
--   The Relative Index Flags construction uses the is Aut Lam inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L44-L49

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)

theorem Formalism.L2.SG.Pf.RelativeIndexFlags.isAutLam_inv {a : S.V ≃ₗ[E] S.V} (ha : IsAutLam S Λ a) : IsAutLam S Λ a⁻¹ := by sorry
