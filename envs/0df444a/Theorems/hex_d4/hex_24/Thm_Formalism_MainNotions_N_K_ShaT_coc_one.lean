-- Prove2me | Theorems.hex_d4.hex_24.Thm_Formalism_MainNotions_N_K_ShaT_coc_one
-- name    : Formalism.MainNotions.N.K.ShaT.coc_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:43:45.936626+00:00
-- url     : https://prove2.me/theorems/d4245401-a340-5d62-924e-c14834540a5b
-- title:
--   Sha T: coc one
-- statement:
--   The Sha T construction uses the coc one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CocZeroOfUnr.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CocZeroOfUnr.lean#L19-L23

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

theorem Formalism.MainNotions.N.K.ShaT.coc_one (c : coZ1s ρ) : (c : G → M) 1 = 0 := by sorry
