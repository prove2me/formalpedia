-- Prove2me | Theorems.hex_94.hex_92.Thm_PositivityTheory_RgUd_T_Alg_Conj2_ss_algebraMap
-- name    : PositivityTheory.RgUd.T.Alg.Conj2.ss_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:51:08.488518+00:00
-- url     : https://prove2.me/theorems/9492ed5d-0e7c-5aba-8297-105f3191bdfa
-- title:
--   Conj2: ss algebra Map
-- statement:
--   The Conj2 construction uses the ss algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/LinearConjugation/ToLinAlgEquivEq.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/LinearConjugation/ToLinAlgEquivEq.lean#L27-L32

import Definitions.hex_d0.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_IsoOfTrace
import Definitions.hex_53.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_LinearConjugation_ToLinAlgEquivEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg PositivityTheory.RgUd.T.Alg.Conj2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Alg.Conj2.ss_algebraMap (c : k) : SS (algebraMap k (Matrix (Fin n) (Fin n) k) c) := by sorry
