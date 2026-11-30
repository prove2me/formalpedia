-- Prove2me | Theorems.hex_b5.hex_49.Thm_P2M_PositivityTheory_RgUd_T_Alg_mem_Bz_of_adjoin__cc588a118ca7
-- name    : P2M_PositivityTheory_RgUd_T_Alg_mem_Bz_of_adjoin__cc588a118ca7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:04:15.72013+00:00
-- url     : https://prove2.me/theorems/b5490c5d-8995-5dc2-b2a4-2ba5b6f0e2e5
-- title:
--   P2 M Positivity Theory Rg Ud T Alg mem Bz of adjoin  cc588a118ca7: P2 M Positivity Theory Rg Ud T Alg mem Bz of adjoin  cc588a118ca7
-- statement:
--   The P2 M Positivity Theory Rg Ud T Alg mem Bz of adjoin  cc588a118ca7 construction uses the P2 M Positivity Theory Rg Ud T Alg mem Bz of adjoin  cc588a118ca7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/MemBzOfAdjoin.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/MemBzOfAdjoin.lean#L16-L19

import Definitions.hex_75.hex_77.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_NilpotentTraces_TrNil
import Definitions.hex_17.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_CoefficientTraces_TraceAllHolds
import Definitions.hex_53.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_LinearConjugation_ToLinAlgEquivEq
import Definitions.hex_ac.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_RestrictionHomomorphisms_ResHomApply
import Definitions.hex_37.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_MemBzOfAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg
open PositivityTheory.RgUd.T
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]

theorem P2M_PositivityTheory_RgUd_T_Alg_mem_Bz_of_adjoin__cc588a118ca7 {n : ℕ} {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} {x s : Matrix (Fin n) (Fin n) k}
    (hx : x ∈ Bz Z) (hs : s ∈ Algebra.adjoin k {x}) : s ∈ Bz Z := by sorry

alias «PositivityTheory».«RgUd».«T».«Alg».«mem_Bz_of_adjoin'» := P2M_PositivityTheory_RgUd_T_Alg_mem_Bz_of_adjoin__cc588a118ca7
