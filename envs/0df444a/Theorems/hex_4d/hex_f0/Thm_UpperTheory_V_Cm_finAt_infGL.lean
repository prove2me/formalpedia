-- Prove2me | Theorems.hex_4d.hex_f0.Thm_UpperTheory_V_Cm_finAt_infGL
-- name    : UpperTheory.V.Cm.finAt_infGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:07:49.517491+00:00
-- url     : https://prove2.me/theorems/4df03b8a-b3a8-4176-bec0-e846d4b4cbc9
-- title:
--   Cm: fin At inf GL
-- statement:
--   The Cm construction uses the fin At inf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/GrpEqMemArchCompact.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/GrpEqMemArchCompact.lean#L109-L114

import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem UpperTheory.V.Cm.finAt_infGL (y : GL (Fin a) (Cinf E)) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
    Reduction.finAt v (infGL E a y) = 1 := by sorry
