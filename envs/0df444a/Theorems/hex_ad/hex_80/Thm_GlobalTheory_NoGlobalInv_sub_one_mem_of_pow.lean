-- Prove2me | Theorems.hex_ad.hex_80.Thm_GlobalTheory_NoGlobalInv_sub_one_mem_of_pow
-- name    : GlobalTheory.NoGlobalInv.sub_one_mem_of_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:01:49.922569+00:00
-- url     : https://prove2.me/theorems/ad807c55-20e0-51d3-b9b3-bd84f33142f7
-- title:
--   No Global Inv: sub one mem of pow
-- statement:
--   The No Global Inv construction uses the sub one mem of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoGaloisInvariantsTorsionCoeffOfSelmerSetup.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoGaloisInvariantsTorsionCoeffOfSelmerSetup.lean#L11-L22

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_9e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoGaloisInvariantsTorsionCoeffOfSelmerSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.NoGlobalInv

theorem GlobalTheory.NoGlobalInv.sub_one_mem_of_pow {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {l : ℕ} (hp : l.Prime)
    (hl : (l : Λ) ∈ IsLocalRing.maximalIdeal Λ) (u : Λ) {n : ℕ} (hu : u ^ (l ^ n) = 1) :
    u - 1 ∈ IsLocalRing.maximalIdeal Λ := by sorry
