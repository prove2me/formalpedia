-- Prove2me | Theorems.hex_82.hex_29.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_space_statement_fourth_clause
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.space_statement_fourth_clause
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:43:20.102154+00:00
-- url     : https://prove2.me/theorems/82292053-2039-545d-89fd-d09ce41a7627
-- title:
--   Standard Monomial Space: space statement fourth clause
-- statement:
--   The Standard Monomial Space construction uses the space statement fourth clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2478-L2523
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2478-L2523

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.space_statement_fourth_clause [NeZero r] {K : ℕ} [NeZero K] (O : Type) [CommRing O] [IsDomain O]
    (m : ℤ → ℤ) (th o : ℤ → ℝ)
    (h1 : XX' O r K F j m th o =
      Submodule.map (segRen F j O (r + K)).toLinearMap (XXZ O (segPairs F j K m th o)))
    (hPol : ∀ (n : ℕ) [NeZero n] (b : Fin (segN F j) → ℕ) (P : PPath n (segN F j) (segLL F j) b)
      (I : ℤ → Finset (Fin n)), IsSt P.mu I → Psi O P.mu I ∈ Pol O n b)
    (hJ1 : ∀ (b' b'' : Fin (segN F j) → ℕ) (P1 : PPath r (segN F j) (segLL F j) b')
      (P2 : PPath K (segN F j) (segLL F j) b''), jointType (KK O) (segLL F j) P1.mu P2.mu ≤ biPol (KK O) b' b'')
    (hcomb : ∀ (b' b'' : Fin (segN F j) → ℕ) (P1 : PPath r (segN F j) (segLL F j) b')
      (P2 : PPath K (segN F j) (segLL F j) b''), (P1.mu, P2.mu) ∈ segPairs F j K m th o ↔
        ((P1.mu, P2.mu) ∈ segPPB F j K m th (b' + b'') ∧ ordOK F j o b' b''))
    (hpaths : ∀ (B : Fin (segN F j) → ℕ) (q : (Fin (segN F j + 1) → Fin r → ℤ) × (Fin (segN F j + 1) → Fin K → ℤ)),
      q ∈ segPPB F j K m th B → ∃ b' b'' : Fin (segN F j) → ℕ, b' + b'' = B ∧
        (∃ P1 : PPath r (segN F j) (segLL F j) b', P1.mu = q.1) ∧
        ∃ P2 : PPath K (segN F j) (segLL F j) b'', P2.mu = q.2)
    (hB3 : ∀ B : Fin (segN F j) → ℕ, (XXZ O (segPPB F j K m th B) : Set _) =
      {f | MvPolynomial.map (algebraMap O (KK O)) f ∈
        ⨆ q ∈ segPPB F j K m th B, jointType (KK O) (segLL F j) q.1 q.2}) :
    (XX' O r K F j m th o : Set (SegRing O r K)) =
      {f | MvPolynomial.map (algebraMap O (KK O)) f ∈ Submodule.map (segRen F j (KK O) (r + K)).toLinearMap
        (⨆ q ∈ segPairs F j K m th o, jointType (KK O) (segLL F j) q.1 q.2)} := by sorry
