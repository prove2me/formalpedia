-- Prove2me | Theorems.hex_b6.hex_9c.Thm_GroundTheory_Global_splitsCompletely_fixedField_of_stabilizer_le
-- name    : GroundTheory.Global.splitsCompletely_fixedField_of_stabilizer_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:47:33.502299+00:00
-- url     : https://prove2.me/theorems/b69c295e-56c9-58e8-92da-afeeab187707
-- title:
--   Global: splits Completely fixed Field of stabilizer le
-- statement:
--   The Global construction uses the splits Completely fixed Field of stabilizer le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Decomposition.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Decomposition.lean#L57-L65

import Mathlib
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField Filter Module AdeleBaseChange SemiLocal IntermediateField
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.splitsCompletely_fixedField_of_stabilizer_le (H : Subgroup Gal(L/K))
    (v : HeightOneSpectrum (𝓞 K))
    (hD : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      MulAction.stabilizer Gal(L/K) w.asIdeal ≤ H) :
    SplitsCompletely (fixedField H) v := by sorry
