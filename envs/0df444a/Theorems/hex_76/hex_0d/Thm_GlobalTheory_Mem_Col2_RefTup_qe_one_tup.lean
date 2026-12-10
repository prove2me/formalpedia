-- Prove2me | Theorems.hex_76.hex_0d.Thm_GlobalTheory_Mem_Col2_RefTup_qe_one_tup
-- name    : GlobalTheory.Mem.Col2.RefTup.qe_one_tup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:51:30.766794+00:00
-- url     : https://prove2.me/theorems/760da701-7e94-5d04-a620-2b00c08a0c7c
-- title:
--   Ref Tup: qe one tup
-- statement:
--   The Ref Tup construction uses the qe one tup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistPrimesReferenceTupleEqEmpty.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistPrimesReferenceTupleEqEmpty.lean#L11-L21

import Mathlib
import Definitions.hex_fd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneFiniteAdeleDetClassOfIsDetLift
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPrimesReferenceTupleEqEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FullDt ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.RefTup

theorem GlobalTheory.Mem.Col2.RefTup.qe_one_tup {X : Fields} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {Sg : Set ℕ} :
    QE sel ((1 : Tup X.F X.E X.K Sg) : Chr X.F X.E X.K) = ∅ := by sorry
