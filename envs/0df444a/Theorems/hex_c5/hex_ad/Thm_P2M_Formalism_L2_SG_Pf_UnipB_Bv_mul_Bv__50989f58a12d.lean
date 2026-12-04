-- Prove2me | Theorems.hex_c5.hex_ad.Thm_P2M_Formalism_L2_SG_Pf_UnipB_Bv_mul_Bv__50989f58a12d
-- name    : P2M_Formalism_L2_SG_Pf_UnipB_Bv_mul_Bv__50989f58a12d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:02:55.648603+00:00
-- url     : https://prove2.me/theorems/c5ad280f-1cde-545a-90ea-20728919af30
-- title:
--   P2 M Formalism L2 SG Pf Unip B Bv mul Bv  50989f58a12d: P2 M Formalism L2 SG Pf Unip B Bv mul Bv  50989f58a12d
-- statement:
--   The P2 M Formalism L2 SG Pf Unip B Bv mul Bv  50989f58a12d construction uses the P2 M Formalism L2 SG Pf Unip B Bv mul Bv  50989f58a12d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L399-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L399-L404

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
variable (v : InfinitePlace X.B.I.F)

theorem P2M_Formalism_L2_SG_Pf_UnipB_Bv_mul_Bv__50989f58a12d : Bv X v * Bv' X v = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«UnipB».«Bv_mul_Bv'» := P2M_Formalism_L2_SG_Pf_UnipB_Bv_mul_Bv__50989f58a12d
