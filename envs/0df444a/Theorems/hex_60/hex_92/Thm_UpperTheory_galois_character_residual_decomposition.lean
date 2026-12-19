-- Prove2me | Theorems.hex_60.hex_92.Thm_UpperTheory_galois_character_residual_decomposition
-- name    : UpperTheory.galois_character_residual_decomposition
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T15:01:49.23754+00:00
-- url     : https://prove2.me/theorems/6092eaec-0e2f-52fb-ad6e-c665d9c2b4ab
-- title:
--   Upper Theory: galois character residual decomposition
-- statement:
--   The Upper Theory construction uses the galois character residual decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/GaloisCharacterResidualDecomposition.lean#L129-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/GaloisCharacterResidualDecomposition.lean#L129-L217

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_2d.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TeichmullerCharacterSpec
import Definitions.hex_3b.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ScNorm
import Definitions.hex_c1.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GaloisCharacterResidualDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing
open GlobalTheory.GalOfCusp UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S2
noncomputable section

theorem UpperTheory.galois_character_residual_decomposition :
    UpperTheory.V.Sd.S2.Chars := by sorry
