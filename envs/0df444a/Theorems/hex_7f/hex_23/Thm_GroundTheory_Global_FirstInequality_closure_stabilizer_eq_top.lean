-- Prove2me | Theorems.hex_7f.hex_23.Thm_GroundTheory_Global_FirstInequality_closure_stabilizer_eq_top
-- name    : GroundTheory.Global.FirstInequality.closure_stabilizer_eq_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:18:59.351114+00:00
-- url     : https://prove2.me/theorems/7f236ada-ee21-481a-9ecd-abb0ea3cfb39
-- title:
--   First Inequality: closure stabilizer eq top
-- statement:
--   The First Inequality construction uses the closure stabilizer eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Decomposition.lean#L81-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Decomposition.lean#L81-L105

import Mathlib
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10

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
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.FirstInequality.closure_stabilizer_eq_top (hFI : FirstInequality.{u})
    {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite) :
    Subgroup.closure (⋃ (w : HeightOneSpectrum (𝓞 L)) (_ : below K w ∉ T),
      (MulAction.stabilizer Gal(L/K) w.asIdeal : Set Gal(L/K))) = ⊤ := by sorry
