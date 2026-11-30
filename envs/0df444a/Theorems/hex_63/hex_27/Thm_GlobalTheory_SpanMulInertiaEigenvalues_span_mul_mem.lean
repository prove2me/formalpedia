-- Prove2me | Theorems.hex_63.hex_27.Thm_GlobalTheory_SpanMulInertiaEigenvalues_span_mul_mem
-- name    : GlobalTheory.SpanMulInertiaEigenvalues.span_mul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:07:10.348176+00:00
-- url     : https://prove2.me/theorems/63271773-1ad8-57e9-a0e4-ead28e8a17c5
-- title:
--   Span Mul Inertia Eigenvalues: span mul mem
-- statement:
--   The Span Mul Inertia Eigenvalues construction uses the span mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanMulMem.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanMulMem.lean#L11-L35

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

theorem GlobalTheory.SpanMulInertiaEigenvalues.span_mul_mem {a b : TensorProduct F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) E}
    (ha : a ∈ Formalism.L2.SG.LocVol.OEv v) (hb : b ∈ Formalism.L2.SG.LocVol.OEv v) :
    a * b ∈ Formalism.L2.SG.LocVol.OEv v := by sorry
