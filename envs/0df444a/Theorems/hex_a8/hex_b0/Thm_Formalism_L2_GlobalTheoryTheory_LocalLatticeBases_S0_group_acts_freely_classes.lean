-- Prove2me | Theorems.hex_a8.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_group_acts_freely_classes
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.group_acts_freely_classes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:53:37.287926+00:00
-- url     : https://prove2.me/theorems/a8b01979-cc94-5277-a757-e83aed0d0895
-- title:
--   S0: group acts freely classes
-- statement:
--   The S0 construction uses the group acts freely classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/GroupActionMulSingleEqDilation.lean#L236-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/GroupActionMulSingleEqDilation.lean#L236-L247

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_52.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_8f.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CoordMapInjective
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_69.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_DiamondCommDistinctPlaces
import Definitions.hex_42.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalDiamondOfSplitIdempotent
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Classical
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.group_acts_freely_classes [Fact (D.mem u).A.T.Prime] (Tf : Forms0 D u) (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (hE : DiamondElementsExist Tf)
    (g : (D.mem u).A.vT → (ZMod (D.mem u).A.T)ˣ) (c : (D.mem u).C.cls 0) (hgc : t2xAc Tf hE g c = c) : g = 1 := by sorry
