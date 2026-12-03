-- Prove2me | Theorems.hex_c6.hex_5e.Thm_GroundTheory_ProfCoh_card_stabilizer_eq_localDegree
-- name    : GroundTheory.ProfCoh.card_stabilizer_eq_localDegree
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:08:56.168925+00:00
-- url     : https://prove2.me/theorems/c65e94f3-0f28-569a-8e96-7274e129366b
-- title:
--   Prof Coh: card stabilizer eq local Degree
-- statement:
--   The Prof Coh construction uses the card stabilizer eq local Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegreeGen.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegreeGen.lean#L32-L34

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

theorem GroundTheory.ProfCoh.card_stabilizer_eq_localDegree (v : HeightOneSpectrum (𝓞 K.1)) (w : SemiLocal.PlacesOver E.1 v) :
    Nat.card (MulAction.stabilizer Gal(E.1/K.1) w.1.asIdeal) = localDegree E v := by sorry
