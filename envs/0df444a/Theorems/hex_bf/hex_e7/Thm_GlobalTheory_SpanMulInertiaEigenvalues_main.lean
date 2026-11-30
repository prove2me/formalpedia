-- Prove2me | Theorems.hex_bf.hex_e7.Thm_GlobalTheory_SpanMulInertiaEigenvalues_main
-- name    : GlobalTheory.SpanMulInertiaEigenvalues.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:21:18.876434+00:00
-- url     : https://prove2.me/theorems/bfe7034e-9f2e-57ac-9851-354a2edbf818
-- title:
--   Span Mul Inertia Eigenvalues: main
-- statement:
--   The Span Mul Inertia Eigenvalues construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanMulMem.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanMulMem.lean#L37-L38

import Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
import Definitions.hex_9c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SpanMulInertiaEigenvalues
open NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.SpanMulInertiaEigenvalues.main : ∀ {F E : Type} [inst : Field F] [inst_1 : NumberField F] [inst_2 : Field E] [inst_3 : Algebra F E] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) {a b : TensorProduct F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) E}, a ∈ Formalism.L2.SG.LocVol.OEv v → b ∈ Formalism.L2.SG.LocVol.OEv v → a * b ∈ Formalism.L2.SG.LocVol.OEv v := by sorry
