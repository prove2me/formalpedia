-- Prove2me | Theorems.hex_69.hex_23.Thm_Formalism_MainNotions_N_KFin_uCol_spec
-- name    : Formalism.MainNotions.N.KFin.uCol_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:40:32.94881+00:00
-- url     : https://prove2.me/theorems/69231e67-382b-5eda-b136-e7b6f38a42b9
-- title:
--   KFin: u Col spec
-- statement:
--   The KFin construction uses the u Col spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L385-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L385-L389

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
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
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KFin
open Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.RepresentationBoundsCohomology.FIN ReciprocityTheory.Gal
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (δO : D.nd.O i)

theorem Formalism.MainNotions.N.KFin.uCol_spec (l : K.Col i dc) (hU : UnrHom i dc l) :
    UnrAdm i dc l (uCol i dc l) ∧ ∃ g, uCol i dc l g = 1 := by sorry
