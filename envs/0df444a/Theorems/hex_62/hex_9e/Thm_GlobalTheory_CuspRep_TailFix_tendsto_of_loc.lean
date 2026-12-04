-- Prove2me | Theorems.hex_62.hex_9e.Thm_GlobalTheory_CuspRep_TailFix_tendsto_of_loc
-- name    : GlobalTheory.CuspRep.TailFix.tendsto_of_loc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:38:58.865136+00:00
-- url     : https://prove2.me/theorems/629e26a3-bd9c-55a4-8a1c-b084d1db2c6f
-- title:
--   Tail Fix: tendsto of loc
-- statement:
--   The Tail Fix construction uses the tendsto of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAutomorphicFormFixedOfLocallyIntegralFixed.lean#L21-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAutomorphicFormFixedOfLocallyIntegralFixed.lean#L21-L35

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
import Definitions.hex_42.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFixedOfMemISup
import Definitions.hex_db.hex_c2.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Spherical
import Definitions.hex_fa.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAutomorphicFormFixedOfLocallyIntegralFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.TailFix
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.CuspRep.TailFix.tendsto_of_loc {α : Type} {l : Filter α} {f : α → Af E} {x : Af E}
    (hx : ∀ v, pLoc E v x ∈ v.adicCompletionIntegers E) (hf : ∀ b v, pLoc E v (f b) ∈ v.adicCompletionIntegers E)
    (h : ∀ v, ∀ᶠ b in l, pLoc E v (f b) = pLoc E v x) : Tendsto f l (𝓝 x) := by sorry
