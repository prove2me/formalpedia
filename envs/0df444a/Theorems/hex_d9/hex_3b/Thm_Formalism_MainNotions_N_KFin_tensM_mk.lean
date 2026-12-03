-- Prove2me | Theorems.hex_d9.hex_3b.Thm_Formalism_MainNotions_N_KFin_tensM_mk
-- name    : Formalism.MainNotions.N.KFin.tensM_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:40:40.896146+00:00
-- url     : https://prove2.me/theorems/d93bd8f7-6763-5275-8d3d-2a532f4c4601
-- title:
--   KFin: tens M mk
-- statement:
--   The KFin construction uses the tens M mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L193-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L193-L200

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
open Formalism.RepresentationBoundsCohomology.SF
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A]
  (n : Type) [Fintype n] [DecidableEq n] (ρ : A →+* Matrix n n O)

theorem Formalism.MainNotions.N.KFin.tensM_mk (u : LatM O O n ρ) (x : FractionRing O) :
    tensM O n ρ u (Submodule.Quotient.mk x) = qVM O n ρ (x • iLM O n ρ u) := by sorry
