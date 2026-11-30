-- Prove2me | Theorems.hex_73.hex_a8.Thm_GroundTheory_Global_card_stabilizer_fixedField_eq
-- name    : GroundTheory.Global.card_stabilizer_fixedField_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:48:16.234543+00:00
-- url     : https://prove2.me/theorems/73a8bee7-75a6-4830-87f1-2d25186e159b
-- title:
--   Global: card stabilizer fixed Field eq
-- statement:
--   The Global construction uses the card stabilizer fixed Field eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Decomposition.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Decomposition.lean#L21-L31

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
omit [NumberField K] [NumberField L] [IsGalois K L]

theorem GroundTheory.Global.card_stabilizer_fixedField_eq (H : Subgroup Gal(L/K)) (w : HeightOneSpectrum (𝓞 L))
    (hD : MulAction.stabilizer Gal(L/K) w.asIdeal ≤ H) [FiniteDimensional K L] :
    Nat.card (MulAction.stabilizer Gal(L/fixedField H) w.asIdeal) =
      Nat.card (MulAction.stabilizer Gal(L/K) w.asIdeal) := by sorry
