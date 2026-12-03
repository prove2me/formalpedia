-- Prove2me | Theorems.hex_81.hex_12.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_Lat_eq_map
-- name    : PositivityTheory.RgUd.T.Desc.SLT.Bi.Lat_eq_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T02:35:13.407867+00:00
-- url     : https://prove2.me/theorems/8112194c-b7bc-5246-b9da-f655e61349a9
-- title:
--   Bi: Lat eq map
-- statement:
--   The Bi construction uses the Lat eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/OpenSlices/LatticeIndices/RelIndexLatConj.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/OpenSlices/LatticeIndices/RelIndexLatConj.lean#L14-L16

import Definitions.hex_66.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_OneAddMemZeroLattice
import Definitions.hex_80.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_DtExistsScaleFin
import Definitions.hex_6d.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_RelIndexLatConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT.Bi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Desc.SLT.Bi.Lat_eq_map (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (m : ℕ) :
    Lat Z m = (Lat Z 0).map (smulA (pi k ^ m)) := by sorry
