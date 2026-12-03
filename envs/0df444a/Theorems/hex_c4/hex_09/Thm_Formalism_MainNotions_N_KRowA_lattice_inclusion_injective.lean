-- Prove2me | Theorems.hex_c4.hex_09.Thm_Formalism_MainNotions_N_KRowA_lattice_inclusion_injective
-- name    : Formalism.MainNotions.N.KRowA.lattice_inclusion_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:52:54.029151+00:00
-- url     : https://prove2.me/theorems/c409e4de-43d2-5117-9cb8-5fcfbbb2893d
-- title:
--   KRow A: lattice inclusion injective
-- statement:
--   The KRow A construction uses the lattice inclusion injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IdempotentPartRepresentationAt.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IdempotentPartRepresentationAt.lean#L103-L105

import Definitions.hex_0b.hex_25.Def_Formalism_AdmissibleDesigns_RowTopOf
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_d3.hex_54.Def_Formalism_AdmissibleDesigns_IdempotentPartRepresentationAt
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
set_option linter.style.haveILetI false
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KRowA
open Formalism.MainNotions.N.KHf Module Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.RepresentationBoundsCohomology.FIN Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
attribute [local instance 2000] K.Topo.fracTopology K.Topo.rTopology
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))

theorem Formalism.MainNotions.N.KRowA.lattice_inclusion_injective : Function.Injective (kap1 i Dd) := by sorry
