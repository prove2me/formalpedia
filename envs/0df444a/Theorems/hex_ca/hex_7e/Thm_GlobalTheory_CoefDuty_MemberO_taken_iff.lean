-- Prove2me | Theorems.hex_ca.hex_7e.Thm_GlobalTheory_CoefDuty_MemberO_taken_iff
-- name    : GlobalTheory.CoefDuty.MemberO.taken_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:59:16.503469+00:00
-- url     : https://prove2.me/theorems/ca7e1d53-baf8-5356-8a09-d02a5446b77b
-- title:
--   Member O: taken iff
-- statement:
--   The Member O construction uses the taken iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContainsAfterLocalization.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContainsAfterLocalization.lean#L30-L32

import Mathlib
import Definitions.hex_95.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BuiltEx
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContainsAfterLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.CoefDuty
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.MemberO
variable {D : D7}
set_option maxHeartbeats 1000000

theorem GlobalTheory.CoefDuty.MemberO.taken_iff (L : LocAll (lay0 D)) (i : L.X.nd.Loc) :
    (∃ r ρ, GoodR (withLoc L).nd i r ∧ TakenWild (withLoc L).nd i r ρ) ↔
      ∃ r ρ, GoodR L.lay.fixZ.nd i r ∧ TakenWild L.lay.fixZ.nd i r ρ := by sorry
