-- Prove2me | Theorems.hex_68.hex_a2.Thm_Formalism_L2_SG_Pf_isotropicSpan_orthogonal_anisotropicVector
-- name    : Formalism.L2.SG.Pf.isotropicSpan_orthogonal_anisotropicVector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:07:44.661183+00:00
-- url     : https://prove2.me/theorems/68a212be-2a58-5e15-8be9-ab7c63d98005
-- title:
--   Pf: isotropic Span orthogonal anisotropic Vector
-- statement:
--   The Pf construction uses the isotropic Span orthogonal anisotropic Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L477-L479
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L477-L479

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}

theorem Formalism.L2.SG.Pf.isotropicSpan_orthogonal_anisotropicVector (F : LFlag S r T) : F.fl.z ∈ orth S (Xsp F) := by sorry
