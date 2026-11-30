-- Prove2me | Theorems.hex_76.hex_87.Thm_GroundTheory_Global_stabilizer_eq_zpowers_arithFrobAt
-- name    : GroundTheory.Global.stabilizer_eq_zpowers_arithFrobAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:53:51.884049+00:00
-- url     : https://prove2.me/theorems/7687d286-9a4b-574f-9273-68993c37be34
-- title:
--   Global: stabilizer eq zpowers arith Frob At
-- statement:
--   The Global construction uses the stabilizer eq zpowers arith Frob At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Decomposition.lean#L116-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Decomposition.lean#L116-L141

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
open AdicLiesOver

theorem GroundTheory.Global.stabilizer_eq_zpowers_arithFrobAt (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    MulAction.stabilizer Gal(L/K) w.asIdeal =
      Subgroup.zpowers (arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal) := by sorry
