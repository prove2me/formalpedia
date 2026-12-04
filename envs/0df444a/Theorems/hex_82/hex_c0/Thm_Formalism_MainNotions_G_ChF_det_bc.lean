-- Prove2me | Theorems.hex_82.hex_c0.Thm_Formalism_MainNotions_G_ChF_det_bc
-- name    : Formalism.MainNotions.G.ChF.det_bc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:13:19.813248+00:00
-- url     : https://prove2.me/theorems/82c047fb-fe14-52d7-89be-1c9f499f6cf7
-- title:
--   Ch F: det bc
-- statement:
--   The Ch F construction uses the det bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypTwA.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypTwA.lean#L32-L35

import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open scoped TensorProduct

theorem Formalism.MainNotions.G.ChF.det_bc {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {n : ℕ} (g : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.det (bc φ g) = Units.map φ.toMonoidHom (Matrix.GeneralLinearGroup.det g) := by sorry
