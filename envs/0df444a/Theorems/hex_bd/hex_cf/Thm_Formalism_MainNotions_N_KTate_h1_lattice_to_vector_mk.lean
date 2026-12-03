-- Prove2me | Theorems.hex_bd.hex_cf.Thm_Formalism_MainNotions_N_KTate_h1_lattice_to_vector_mk
-- name    : Formalism.MainNotions.N.KTate.h1_lattice_to_vector_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:47:43.329269+00:00
-- url     : https://prove2.me/theorems/bdcf2673-7bce-5076-ada3-fac66357f130
-- title:
--   KTate: h1 lattice to vector mk
-- statement:
--   The KTate construction uses the h1 lattice to vector mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemIntegralSpanIffImage.lean#L307-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemIntegralSpanIffImage.lean#L307-L308

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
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
open Classical Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.NG
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KTate
open Formalism.MainNotions.N.KHf
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL OL : Type} [Field Qp] [Field LL] [Algebra Qp LL]
  [CommRing OL] [IsDomain OL] [Algebra OL LL] [TopologicalSpace LL] (A : GRep G Qp LL OL)
variable [CompactSpace G]

theorem Formalism.MainNotions.N.KTate.h1_lattice_to_vector_mk (LA : Lattice (O := OL) A.ρ) (c : ↥(latticeCocycles LA)) :
    h1TV A LA (Submodule.Quotient.mk c) = Submodule.Quotient.mk (incT A LA c) := by sorry
