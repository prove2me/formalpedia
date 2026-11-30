-- Prove2me | Theorems.hex_b3.hex_20.Thm_Formalism_HermitianLatticeCounting_P_lie_algebra_nilpotent_part_holds
-- name    : Formalism.HermitianLatticeCounting.P.lie_algebra_nilpotent_part_holds
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:37:51.483544+00:00
-- url     : https://prove2.me/theorems/b320234f-aa90-4418-858a-887a47fd0ed9
-- title:
--   P: lie algebra nilpotent part holds
-- statement:
--   The P construction uses the lie algebra nilpotent part holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/BlockMinorAbsoluteOfExplicit.lean#L71-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/BlockMinorAbsoluteOfExplicit.lean#L71-L119

import Definitions.hex_97.hex_46.Def_Formalism_FlagUnipotentLattices_StabiliserComplementDecomposition
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f1.hex_5f.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorAbsoluteOfExplicit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix
open scoped ComplexConjugate TensorProduct
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
open Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.QuantumDeterminants

theorem Formalism.HermitianLatticeCounting.P.lie_algebra_nilpotent_part_holds : RankTwoSkewInNilradical := by sorry
