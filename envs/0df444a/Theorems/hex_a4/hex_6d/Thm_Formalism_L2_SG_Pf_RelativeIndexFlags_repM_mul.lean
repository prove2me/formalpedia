-- Prove2me | Theorems.hex_a4.hex_6d.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_repM_mul
-- name    : Formalism.L2.SG.Pf.RelativeIndexFlags.repM_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:40:27.595341+00:00
-- url     : https://prove2.me/theorems/a46d96bf-ff27-5419-8738-43c2d6e1daee
-- title:
--   Relative Index Flags: rep M mul
-- statement:
--   The Relative Index Flags construction uses the rep M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/ExistsUpUni.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/ExistsUpUni.lean#L30-L34

import Mathlib
import Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_04.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_ExistsUpUni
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
variable {f : Fin (r + 1) → S.V}

theorem Formalism.L2.SG.Pf.RelativeIndexFlags.repM_mul {φ ψ : S.V ≃ₗ[E] S.V} {A B : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
    (hA : RepM f φ A) (hB : RepM f ψ B) : RepM f (φ * ψ) (A * B) := by sorry
