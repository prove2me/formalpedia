-- Prove2me | Theorems.hex_52.hex_66.Thm_UpperTheory_V_Fr_alg_vertex
-- name    : UpperTheory.V.Fr.alg_vertex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:01:40.460869+00:00
-- url     : https://prove2.me/theorems/52661678-555b-47bd-bc5d-fbd50bcc8ee5
-- title:
--   Fr: alg vertex
-- statement:
--   The Fr construction uses the alg vertex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/AlgVertex.lean#L5-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/AlgVertex.lean#L5-L53

import Definitions.hex_f7.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgDefs
import Definitions.hex_65.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgVertex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.alg_vertex :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] {F : Frame l (ResidueField O)} {n : ℕ} (C : Type) [CommRing C] [Algebra O C] [IsCO O C] {K : Type} [CommRing K] [Algebra C K] (ρ : NRep F n K), Cone O C ρ → HasVertex (ρ.part C) := by sorry
