-- Prove2me | Theorems.hex_77.hex_36.Thm_Formalism_MainNotions_SumRepresentations_psiChi_span
-- name    : Formalism.MainNotions.SumRepresentations.psiChi_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:30:34.406707+00:00
-- url     : https://prove2.me/theorems/77360ca1-83ec-4feb-97d3-d4db2d661805
-- title:
--   Sum Representations: psi Chi span
-- statement:
--   The Sum Representations construction uses the psi Chi span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L718-L744
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L718-L744

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))}
  {π : N.X i} {S : IdempotentChoiceData N i}

theorem Formalism.MainNotions.SumRepresentations.psiChi_span (hG : Formalism.MainNotions.SumRepresentations.At.IdempotentChoiceProperties N r ρ π S) (c : Fin R.t) {m : ℕ} (f : Fin m → N.X i → N.O i)
    (hf : ∀ k, f k ∈ N.T i) (g : Fin m → GE N) :
    InR' N r S (fun x' => ∑ k, f k (S.p x') • rO N i r (S.p x') (g k)) ∧
    S.ψχ c (fun x' => ∑ k, f k (S.p x') • rO N i r (S.p x') (g k)) =
      ∑ k, f k π * ((chiU N i ((c : ℕ) + 1) (g k) : (N.O i)ˣ) : N.O i) := by sorry
