-- Prove2me | Theorems.hex_8d.hex_62.Thm_P2M_Formalism_L2_G_Model_map_smul__1ab45f49704e
-- name    : P2M_Formalism_L2_G_Model_map_smul__1ab45f49704e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:27:30.255573+00:00
-- url     : https://prove2.me/theorems/8d6258de-f2db-4772-83a7-1476ca1c3a99
-- title:
--   P2 M Formalism L2 G Model map smul  1ab45f49704e: P2 M Formalism L2 G Model map smul  1ab45f49704e
-- statement:
--   The P2 M Formalism L2 G Model map smul  1ab45f49704e construction uses the P2 M Formalism L2 G Model map smul  1ab45f49704e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L29-L31

import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_Formalism_L2_G_Model_map_smul__1ab45f49704e {O Kf σ : Type} [CommRing O] [Field Kf] [Algebra O Kf] (w : O) (f : MvPolynomial σ O) :
    map (algebraMap O Kf) (w • f) = algebraMap O Kf w • map (algebraMap O Kf) f := by sorry

alias «Formalism».«L2».«G».«Model».«map_smul'» := P2M_Formalism_L2_G_Model_map_smul__1ab45f49704e
