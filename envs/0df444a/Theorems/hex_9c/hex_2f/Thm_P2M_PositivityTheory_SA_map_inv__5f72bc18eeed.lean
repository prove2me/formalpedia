-- Prove2me | Theorems.hex_9c.hex_2f.Thm_P2M_PositivityTheory_SA_map_inv__5f72bc18eeed
-- name    : P2M_PositivityTheory_SA_map_inv__5f72bc18eeed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:39:21.231479+00:00
-- url     : https://prove2.me/theorems/9c2f7415-771f-54a6-b4ab-f99642333490
-- title:
--   P2 M Positivity Theory SA map inv  5f72bc18eeed: P2 M Positivity Theory SA map inv  5f72bc18eeed
-- statement:
--   The P2 M Positivity Theory SA map inv  5f72bc18eeed construction uses the P2 M Positivity Theory SA map inv  5f72bc18eeed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/Cayley.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/Cayley.lean#L35-L37

import Definitions.hex_9b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CayleyTransformUnitarySkewInvolutive
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley
import Theorems.hex_c6.hex_e0.Thm_P2M_GlobalTheory_UnRep_WeakApprox_map_inv__258392d9c0ad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SA
open Matrix Filter Topology

theorem P2M_PositivityTheory_SA_map_inv__5f72bc18eeed {K R n : Type} [Field K] [CommRing R] [Fintype n] [DecidableEq n] (ι : K →+* R) {A : Matrix n n K}
    (h : A.det ≠ 0) : (A⁻¹).map ι = (A.map ι)⁻¹ := by sorry

alias «PositivityTheory».«SA».«map_inv'» := P2M_PositivityTheory_SA_map_inv__5f72bc18eeed
