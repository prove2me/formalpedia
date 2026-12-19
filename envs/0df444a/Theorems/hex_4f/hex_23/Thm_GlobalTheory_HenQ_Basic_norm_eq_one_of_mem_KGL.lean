-- Prove2me | Theorems.hex_4f.hex_23.Thm_GlobalTheory_HenQ_Basic_norm_eq_one_of_mem_KGL
-- name    : GlobalTheory.HenQ.Basic.norm_eq_one_of_mem_KGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:38:42.045367+00:00
-- url     : https://prove2.me/theorems/4f23d33c-b3b6-522b-98ee-afa33b076dc3
-- title:
--   Basic: norm eq one of mem KGL
-- statement:
--   The Basic construction uses the norm eq one of mem KGL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenKGLInvEntries.lean#L117-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenKGLInvEntries.lean#L117-L124

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenKGLInvEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GroundTheory.Automorphic UpperTheory.V.Af
open GlobalTheory.CuspRep (GA Af Ad pFin pLoc)
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Basic
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.HenQ.Basic.norm_eq_one_of_mem_KGL (w : HeightOneSpectrum (𝓞 K)) {a : GL (Fin n) (w.adicCompletion K)}
    (ha : a ∈ GlobalTheory.LFun.KGL w n) : ‖a.val.det‖ = 1 := by sorry
