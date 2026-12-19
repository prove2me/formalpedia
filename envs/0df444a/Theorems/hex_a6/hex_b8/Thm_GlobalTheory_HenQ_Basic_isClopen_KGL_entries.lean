-- Prove2me | Theorems.hex_a6.hex_b8.Thm_GlobalTheory_HenQ_Basic_isClopen_KGL_entries
-- name    : GlobalTheory.HenQ.Basic.isClopen_KGL_entries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:39:20.738978+00:00
-- url     : https://prove2.me/theorems/a6b8d6ea-a95d-5af2-9de7-06c47be44052
-- title:
--   Basic: is Clopen KGL entries
-- statement:
--   The Basic construction uses the is Clopen KGL entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenKGLInvEntries.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenKGLInvEntries.lean#L47-L54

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

theorem GlobalTheory.HenQ.Basic.isClopen_KGL_entries (w : HeightOneSpectrum (𝓞 K)) :
    IsClopen {g : GA K n | ∀ i j, (locAt w g).val i j ∈ Formalism.UG.Ov K w} := by sorry
