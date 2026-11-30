-- Prove2me | Theorems.hex_b5.hex_75.Thm_Formalism_MainNotions_G_Inhab_const_of_dualWeyl
-- name    : Formalism.MainNotions.G.Inhab.const_of_dualWeyl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:33:10.716644+00:00
-- url     : https://prove2.me/theorems/b57547e7-d896-5811-ba3e-3a62ace8d4eb
-- title:
--   Inhab: const of dual Weyl
-- statement:
--   The Inhab construction uses the const of dual Weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataLPa.lean#L68-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataLPa.lean#L68-L80

import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_fa.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable (R K : Type) [CommRing R] [Field K] [Algebra R K]

theorem Formalism.MainNotions.G.Inhab.const_of_dualWeyl (r n : ℕ) (F : MvPolynomial (Fin r × Fin n) K) (hF : F ∈ dualWeyl K r n 0) :
    F = C (constantCoeff F) := by sorry
