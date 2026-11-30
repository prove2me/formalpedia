-- Prove2me | Theorems.hex_5f.hex_d2.Thm_GlobalTheory_Cut_Cob_map_smul_mulVec
-- name    : GlobalTheory.Cut.Cob.map_smul_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:47:22.206054+00:00
-- url     : https://prove2.me/theorems/5fd22ee4-4578-4905-9c7a-9d4532654568
-- title:
--   Cob: map smul mul Vec
-- statement:
--   The Cob construction uses the map smul mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCoboundariesAmongBlockCocyclesLe.lean#L221-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCoboundariesAmongBlockCocyclesLe.lean#L221-L226

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
import Definitions.hex_76.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Cob
variable {D : D7} {i : D.nd.Loc} {r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))}
  {ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))} {π : D.nd.X i} {S : IdempotentChoiceData D.nd i}

theorem GlobalTheory.Cut.Cob.map_smul_mulVec {k : ℕ} (a : D.nd.O i) (A : Matrix (Fin k) (Fin k) (D.nd.O i)) (v : Fin k → KK D.nd i) :
    ((a • A).map (toK D.nd i)).mulVec v = toK D.nd i a • (A.map (toK D.nd i)).mulVec v := by sorry
