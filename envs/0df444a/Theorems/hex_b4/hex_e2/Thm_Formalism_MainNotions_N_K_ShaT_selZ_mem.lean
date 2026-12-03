-- Prove2me | Theorems.hex_b4.hex_e2.Thm_Formalism_MainNotions_N_K_ShaT_selZ_mem
-- name    : Formalism.MainNotions.N.K.ShaT.selZ_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:43:46.669539+00:00
-- url     : https://prove2.me/theorems/b4e2dbc2-3189-5d88-af3a-8a13798ef288
-- title:
--   Sha T: sel Z mem
-- statement:
--   The Sha T construction uses the sel Z mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CocZeroOfUnr.lean#L134-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CocZeroOfUnr.lean#L134-L139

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
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (e : ℕ)

theorem Formalism.MainNotions.N.K.ShaT.selZ_mem {x : H1z (qzE i e)} (hx : x ∈ selZ i dc e) :
    x ∈ lcH1 (qzE i e) ∧ (∀ v, x ∈ unrH1 (qzE i e) (Io i v)) ∧ (∀ v, x ∈ unrH1 (qzE i e) (IS i v)) ∧
      ∀ w ∈ Pall i dc, NG.resH1 (qzE i e) (decs D.host.E (Aw i dc) w) x ∈
        Fsha (qzE i e) (decs D.host.E (Aw i dc)) (I i dc) (qsN i dc) w := by sorry
