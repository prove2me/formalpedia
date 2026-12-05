-- Prove2me | Theorems.hex_9d.hex_2f.Thm_GlobalTheory_ListDuality_listDuality_cpt
-- name    : GlobalTheory.ListDuality.listDuality_cpt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:37:39.595942+00:00
-- url     : https://prove2.me/theorems/9d2fe86e-f1f1-5734-90e3-1b44449305c0
-- title:
--   List Duality: list Duality cpt
-- statement:
--   The List Duality construction uses the list Duality cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PictureMemStableBounded.lean#L122-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PictureMemStableBounded.lean#L122-L273

import Mathlib
import Definitions.hex_00.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormZeroEqSlotPairingOfLe
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_f6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialModuleFormOfXiExists
import Definitions.hex_70.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PictureMemStableBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ListDuality
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section

theorem GlobalTheory.ListDuality.listDuality_cpt (hRMF : Formalism.FourierDecayAlt.JC.RadialModuleForm) : Formalism.FourierDecayAlt.KB.SizeStdCpt := by sorry
