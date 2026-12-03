-- Prove2me | Theorems.hex_70.hex_bd.Thm_GroundTheory_ProfCoh_finrank_eq_localDegree
-- name    : GroundTheory.ProfCoh.finrank_eq_localDegree
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:10:05.302155+00:00
-- url     : https://prove2.me/theorems/70bdb84a-264d-5b1a-aa20-6208babaff21
-- title:
--   Prof Coh: finrank eq local Degree
-- statement:
--   The Prof Coh construction uses the finrank eq local Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegreeGen.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegreeGen.lean#L26-L30

import Mathlib
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_41.hex_54.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegreeGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global FiniteSubfield IsDedekindDomain Module
open scoped GroundTheory.Global.SemiLocal Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K E : FiniteSubfield} [Fact (K ≤ E)] [IsGalois K.1 E.1]

theorem GroundTheory.ProfCoh.finrank_eq_localDegree (v : HeightOneSpectrum (𝓞 K.1)) (w : SemiLocal.PlacesOver E.1 v) :
    finrank (v.adicCompletion K.1) (w.1.adicCompletion E.1) = localDegree E v := by sorry
