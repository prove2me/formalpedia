-- Prove2me | Theorems.hex_5c.hex_cd.Thm_P2M_Formalism_L2_SG_Pf_inHHC_holds_of___07075f6f1b52
-- name    : P2M_Formalism_L2_SG_Pf_inHHC_holds_of___07075f6f1b52
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:20:48.702295+00:00
-- url     : https://prove2.me/theorems/5ccd2a70-be51-51db-b6c0-7d680f407579
-- title:
--   P2 M Formalism L2 SG Pf in HHC holds of   07075f6f1b52: P2 M Formalism L2 SG Pf in HHC holds of   07075f6f1b52
-- statement:
--   The P2 M Formalism L2 SG Pf in HHC holds of   07075f6f1b52 construction uses the P2 M Formalism L2 SG Pf in HHC holds of   07075f6f1b52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHClosed.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHClosed.lean#L54-L59

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_92.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinal
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_bc.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf

theorem P2M_Formalism_L2_SG_Pf_inHHC_holds_of___07075f6f1b52 (hS : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), KsetSplit X u)
    (hN : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), UnipotentConjugateInLevel X u)
    (hL : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), RatLevi X u)
    (hP : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), PsiProd X u) :
    Formalism.L2.SG.Full.InHHC := by sorry

alias «Formalism».«L2».«SG».«Pf».«inHHC_holds_of''» := P2M_Formalism_L2_SG_Pf_inHHC_holds_of___07075f6f1b52
