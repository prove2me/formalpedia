-- Prove2me | Theorems.hex_ac.hex_8b.Thm_P2M_Formalism_L2_SG_Pf_UnipB_Bm__mulVec_ecb3dccfd1b1
-- name    : P2M_Formalism_L2_SG_Pf_UnipB_Bm__mulVec_ecb3dccfd1b1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:15:45.770857+00:00
-- url     : https://prove2.me/theorems/ac8b9c64-30ac-527d-bcb2-68c45adc7aff
-- title:
--   P2 M Formalism L2 SG Pf Unip B Bm  mul Vec ecb3dccfd1b1: P2 M Formalism L2 SG Pf Unip B Bm  mul Vec ecb3dccfd1b1
-- statement:
--   The P2 M Formalism L2 SG Pf Unip B Bm  mul Vec ecb3dccfd1b1 construction uses the P2 M Formalism L2 SG Pf Unip B Bm  mul Vec ecb3dccfd1b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L220-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L220-L225

import Mathlib
import Definitions.hex_3d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipTool
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D)
variable (u : D.what₂.Word)

theorem P2M_Formalism_L2_SG_Pf_UnipB_Bm__mulVec_ecb3dccfd1b1 (x : Fin X.B.I.n → X.B.I.E) : Bm' X *ᵥ x = cE X x := by sorry

alias «Formalism».«L2».«SG».«Pf».«UnipB».«Bm'_mulVec» := P2M_Formalism_L2_SG_Pf_UnipB_Bm__mulVec_ecb3dccfd1b1
