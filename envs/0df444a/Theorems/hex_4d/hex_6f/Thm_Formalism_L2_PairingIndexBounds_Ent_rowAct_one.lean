-- Prove2me | Theorems.hex_4d.hex_6f.Thm_Formalism_L2_PairingIndexBounds_Ent_rowAct_one
-- name    : Formalism.L2.PairingIndexBounds.Ent.rowAct_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:35:08.08587+00:00
-- url     : https://prove2.me/theorems/4d6f6aff-1519-5443-bbd4-3307e34c17d0
-- title:
--   Ent: row Act one
-- statement:
--   The Ent construction uses the row Act one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/FockRSmulLeft.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/FockRSmulLeft.lean#L53-L60

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G

theorem Formalism.L2.PairingIndexBounds.Ent.rowAct_one {R : Type} [CommRing R] {k n : ℕ} (F : MvPolynomial (Fin k × Fin n) R) : rowAct R (1 : Matrix (Fin k) (Fin k) R) F = F := by sorry
