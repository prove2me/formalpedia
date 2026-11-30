-- Prove2me | Theorems.hex_66.hex_98.Thm_P2M_Formalism_L2_G_Model_rowAct_one__ab955aeff59e
-- name    : P2M_Formalism_L2_G_Model_rowAct_one__ab955aeff59e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:39:24.578118+00:00
-- url     : https://prove2.me/theorems/6698278a-5af7-48e7-90bb-c9ae06ea4b72
-- title:
--   P2 M Formalism L2 G Model row Act one  ab955aeff59e: P2 M Formalism L2 G Model row Act one  ab955aeff59e
-- statement:
--   The P2 M Formalism L2 G Model row Act one  ab955aeff59e construction uses the P2 M Formalism L2 G Model row Act one  ab955aeff59e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L12-L15

import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility

theorem P2M_Formalism_L2_G_Model_rowAct_one__ab955aeff59e (R : Type) [CommRing R] (k n : ℕ) : rowAct R (n := n) (1 : Matrix (Fin k) (Fin k) R) = AlgHom.id R _ := by sorry

alias «Formalism».«L2».«G».«Model».«rowAct_one'» := P2M_Formalism_L2_G_Model_rowAct_one__ab955aeff59e
