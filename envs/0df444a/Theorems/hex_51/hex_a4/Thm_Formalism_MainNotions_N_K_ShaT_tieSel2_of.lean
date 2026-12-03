-- Prove2me | Theorems.hex_51.hex_a4.Thm_Formalism_MainNotions_N_K_ShaT_tieSel2_of
-- name    : Formalism.MainNotions.N.K.ShaT.tieSel2_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:47:40.632074+00:00
-- url     : https://prove2.me/theorems/51a473b8-a9e7-586b-b33a-119e3233c784
-- title:
--   Sha T: tie Sel2 of
-- statement:
--   The Sha T construction uses the tie Sel2 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/H1MapMemLcH1.lean#L217-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/H1MapMemLcH1.lean#L217-L229

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_a3.hex_60.Def_Formalism_AdmissibleDesigns_SmulEval
import Definitions.hex_8e.hex_ff.Def_Formalism_AdmissibleDesigns_H1MapMemLcH1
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
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]

theorem Formalism.MainNotions.N.K.ShaT.tieSel2_of (F0 : ∀ w, Submodule (D.nd.O i) (H1z (resU i dc Dd 0 w))) (c : Fin (D.R.t + 1))
    (hc : 2 ≤ (c : ℕ)) (hB : BlockTwistedCyclotomic i Dd c) (hC : CoefChange (D.nd.l i) (D.nd.O i))
    (hZ : ZlSha i dc ((c : ℕ) - 1)) :
    Module.length (D.nd.O i) ↥(selChi (Mc i Dd c) Dd.r Dd.χ (colIdx i dc) (decs D.host.E (Aw i dc)) (rowsN i dc)
        (qsN i dc) (Fall i dc Dd F0 c) (Io i) (IS i)) ≤ ShaN i ((c : ℕ) - 1) := by sorry
