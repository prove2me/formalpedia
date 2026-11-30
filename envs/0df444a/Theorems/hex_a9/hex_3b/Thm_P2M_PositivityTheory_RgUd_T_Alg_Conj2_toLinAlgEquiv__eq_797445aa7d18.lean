-- Prove2me | Theorems.hex_a9.hex_3b.Thm_P2M_PositivityTheory_RgUd_T_Alg_Conj2_toLinAlgEquiv__eq_797445aa7d18
-- name    : P2M_PositivityTheory_RgUd_T_Alg_Conj2_toLinAlgEquiv__eq_797445aa7d18
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:59:48.735727+00:00
-- url     : https://prove2.me/theorems/a93b6acb-6a14-4c3b-bb0c-402335ff0839
-- title:
--   P2 M Positivity Theory Rg Ud T Alg Conj2 to Lin Alg Equiv  eq 797445aa7d18: P2 M Positivity Theory Rg Ud T Alg Conj2 to Lin Alg Equiv  eq 797445aa7d18
-- statement:
--   The P2 M Positivity Theory Rg Ud T Alg Conj2 to Lin Alg Equiv  eq 797445aa7d18 construction uses the P2 M Positivity Theory Rg Ud T Alg Conj2 to Lin Alg Equiv  eq 797445aa7d18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/LinearConjugation/ToLinAlgEquivEq.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/LinearConjugation/ToLinAlgEquivEq.lean#L15-L15

import Definitions.hex_d0.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_IsoOfTrace
import Definitions.hex_53.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_LinearConjugation_ToLinAlgEquivEq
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

theorem P2M_PositivityTheory_RgUd_T_Alg_Conj2_toLinAlgEquiv__eq_797445aa7d18 (a : Matrix (Fin n) (Fin n) k) : Matrix.toLinAlgEquiv' a = Matrix.toLin' a := by sorry

alias «PositivityTheory».«RgUd».«T».«Alg».«Conj2».«toLinAlgEquiv'_eq» := P2M_PositivityTheory_RgUd_T_Alg_Conj2_toLinAlgEquiv__eq_797445aa7d18
