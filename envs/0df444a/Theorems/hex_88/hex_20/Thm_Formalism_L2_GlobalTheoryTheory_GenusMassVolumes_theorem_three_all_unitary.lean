-- Prove2me | Theorems.hex_88.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_theorem_three_all_unitary
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.theorem_three_all_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:55:40.174528+00:00
-- url     : https://prove2.me/theorems/88206bc6-1398-4688-87b6-a59a89fba562
-- title:
--   Genus Mass Volumes: theorem three all unitary
-- statement:
--   The Genus Mass Volumes construction uses the theorem three all unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/TheoremThreeAllUnitary.lean#L209-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/TheoremThreeAllUnitary.lean#L209-L257

import Definitions.hex_aa.hex_68.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_VolumeAndDsigCompatOfCompatibleData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.theorem_three_all_unitary (D : D7) (C3 : ℝ) (hC3 : 1 ≤ C3) (hc : cdScaleTie D) (hHC : HCFormalDegree D)
    (hT : FamilyMassLastLine D) : RepresentationDimensionGeneral D C3 := by sorry
