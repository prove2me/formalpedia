-- Prove2me | Theorems.hex_5a.hex_cf.Thm_Formalism_MainNotions_N_K_ShaT_coc_conj_cob
-- name    : Formalism.MainNotions.N.K.ShaT.coc_conj_cob
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:43:44.233626+00:00
-- url     : https://prove2.me/theorems/5acf6c01-34f4-54a7-93a8-6f3bfe81a22c
-- title:
--   Sha T: coc conj cob
-- statement:
--   The Sha T construction uses the coc conj cob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CocZeroOfUnr.lean#L113-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CocZeroOfUnr.lean#L113-L126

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

theorem Formalism.MainNotions.N.K.ShaT.coc_conj_cob (c : coZ1s ρ) (τ k : G) (m0 : M) (hk : (c : G → M) k = ρ k m0 - m0) :
    (c : G → M) (τ * k * τ⁻¹) =
      ρ (τ * k * τ⁻¹) (ρ τ m0 - (c : G → M) τ) - (ρ τ m0 - (c : G → M) τ) := by sorry
