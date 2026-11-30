-- Prove2me | Theorems.hex_89.hex_e0.Thm_P2M_GlobalTheory_SepReal_ProjSm_one_mem__b81df9919ae7
-- name    : P2M_GlobalTheory_SepReal_ProjSm_one_mem__b81df9919ae7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:14:25.138522+00:00
-- url     : https://prove2.me/theorems/89e00043-1e34-539a-af6a-d09ac4a55005
-- title:
--   P2 M Global Theory Sep Real Proj Sm one mem  b81df9919ae7: P2 M Global Theory Sep Real Proj Sm one mem  b81df9919ae7
-- statement:
--   The P2 M Global Theory Sep Real Proj Sm one mem  b81df9919ae7 construction uses the P2 M Global Theory Sep Real Proj Sm one mem  b81df9919ae7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProjectionSmooth.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProjectionSmooth.lean#L21-L22

import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_db.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.ProjSm
variable {m : ℕ}

theorem P2M_GlobalTheory_SepReal_ProjSm_one_mem__b81df9919ae7 (ε : Fin m → Bool) : (1 : Mat m) ∈ UJset ε := by sorry

alias «GlobalTheory».«SepReal».«ProjSm».«one_mem'» := P2M_GlobalTheory_SepReal_ProjSm_one_mem__b81df9919ae7
