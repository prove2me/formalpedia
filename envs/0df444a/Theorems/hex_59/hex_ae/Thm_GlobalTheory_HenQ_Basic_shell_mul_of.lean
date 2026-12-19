-- Prove2me | Theorems.hex_59.hex_ae.Thm_GlobalTheory_HenQ_Basic_shell_mul_of
-- name    : GlobalTheory.HenQ.Basic.shell_mul_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:38:48.612394+00:00
-- url     : https://prove2.me/theorems/59aefbfd-8932-5c06-a2f9-f821d0ca4ddf
-- title:
--   Basic: shell mul of
-- statement:
--   The Basic construction uses the shell mul of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenKGLInvEntries.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenKGLInvEntries.lean#L126-L133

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

theorem GlobalTheory.HenQ.Basic.shell_mul_of (w : HeightOneSpectrum (𝓞 K)) (k : ℕ) (y a b : GL (Fin n) (w.adicCompletion K))
    (ha : a ∈ GlobalTheory.LFun.KGL w n) (hb : b ∈ GlobalTheory.LFun.KGL w n) (hy : y ∈ Shell w n k) : a * y * b ∈ Shell w n k := by sorry
