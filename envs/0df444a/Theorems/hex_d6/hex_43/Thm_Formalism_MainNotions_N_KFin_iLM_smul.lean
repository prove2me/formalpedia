-- Prove2me | Theorems.hex_d6.hex_43.Thm_Formalism_MainNotions_N_KFin_iLM_smul
-- name    : Formalism.MainNotions.N.KFin.iLM_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:40:31.788008+00:00
-- url     : https://prove2.me/theorems/d64341e8-d0a4-539c-a853-554744212693
-- title:
--   KFin: i LM smul
-- statement:
--   The KFin construction uses the i LM smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L185-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L185-L191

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

theorem Formalism.MainNotions.N.KFin.iLM_smul (a : A) (u : LatM O O n ρ) : iLM O n ρ (a • u) = a • iLM O n ρ u := by sorry
