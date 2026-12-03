-- Prove2me | Theorems.hex_67.hex_e2.Thm_Formalism_MainNotions_N_K_ShaT_coc_zero_of_unr
-- name    : Formalism.MainNotions.N.K.ShaT.coc_zero_of_unr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:43:44.290084+00:00
-- url     : https://prove2.me/theorems/67e23302-d09e-518e-a874-edce4dd256fa
-- title:
--   Sha T: coc zero of unr
-- statement:
--   The Sha T construction uses the coc zero of unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CocZeroOfUnr.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CocZeroOfUnr.lean#L38-L45

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_81.hex_6e.Def_Formalism_AdmissibleDesigns_CocZeroOfUnr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN Pointwise
variable {R G M : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] (ρ : Representation R G M)

theorem Formalism.MainNotions.N.K.ShaT.coc_zero_of_unr (c : coZ1s ρ) (J : Subgroup G) (hJ : ∀ g ∈ J, ∀ m, ρ g m = m)
    (h : resH1 ρ J (Submodule.Quotient.mk c) = 0) : ∀ g ∈ J, (c : G → M) g = 0 := by sorry
