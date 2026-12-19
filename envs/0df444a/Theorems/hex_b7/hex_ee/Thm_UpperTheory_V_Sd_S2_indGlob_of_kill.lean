-- Prove2me | Theorems.hex_b7.hex_ee.Thm_UpperTheory_V_Sd_S2_indGlob_of_kill
-- name    : UpperTheory.V.Sd.S2.indGlob_of_kill
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T15:28:19.54949+00:00
-- url     : https://prove2.me/theorems/b7ee5929-abe8-544f-bc95-4ddff202e032
-- title:
--   S2: ind Glob of kill
-- statement:
--   The S2 construction uses the ind Glob of kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/QuadraticSplitting/IndGlobOfKill.lean#L81-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/QuadraticSplitting/IndGlobOfKill.lean#L81-L143

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_d5.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MixMatrixResidueProperties
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
import Definitions.hex_78.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_IndGlobOfKill
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S2 GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.HV

theorem UpperTheory.V.Sd.S2.indGlob_of_kill (hk : IndKill) : IndGlob := by sorry
