-- Prove2me | Theorems.hex_8f.hex_5f.Thm_UpperTheory_induced_irreducible
-- name    : UpperTheory.induced_irreducible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T17:32:27.151087+00:00
-- url     : https://prove2.me/theorems/8f5f9ae2-7584-5548-9af3-9450eddeaaa2
-- title:
--   Upper Theory: induced irreducible
-- statement:
--   The Upper Theory construction uses the induced irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/InducedIrreducible.lean#L64-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/InducedIrreducible.lean#L64-L141

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_9c.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MixInvariantPlaneDecomposition
import Definitions.hex_fa.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MixSignTwist
import Definitions.hex_c8.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ResidualCharactersPsiNe
import Definitions.hex_43.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_IrrAb
import Definitions.hex_92.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_ResFacts
import Definitions.hex_61.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InducedIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Ws UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Sd.S2

theorem UpperTheory.induced_irreducible :
    UpperTheory.V.Sd.S2.IndIrr := by sorry
