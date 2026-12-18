-- Prove2me | Theorems.hex_cf.hex_aa.Thm_GlobalTheory_T_kernel_bound_gives_constant_bound
-- name    : GlobalTheory.T.kernel_bound_gives_constant_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:18:50.458923+00:00
-- url     : https://prove2.me/theorems/cfaab5ed-c93a-5196-b72c-7fe06d51e45a
-- title:
--   T: kernel bound gives constant bound
-- statement:
--   The T construction uses the kernel bound gives constant bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelBoundGivesConstantBoundStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelBoundGivesConstantBoundStatement.lean#L13-L14

import Mathlib
import Definitions.hex_fd.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelBoundGivesConstantBound
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_30.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelBoundGivesConstantBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernel_bound_gives_constant_bound : Hypotheses2 → HypothesesH → GlobalTheory.Published.DemaillyRegularisation → KernelSt → ConstSt := by sorry
