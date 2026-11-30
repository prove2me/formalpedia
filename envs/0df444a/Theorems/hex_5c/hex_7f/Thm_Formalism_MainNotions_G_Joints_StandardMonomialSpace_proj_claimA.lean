-- Prove2me | Theorems.hex_5c.hex_7f.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_claimA
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_claimA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:48:53.462082+00:00
-- url     : https://prove2.me/theorems/5c7f8eed-85e3-476e-934b-725a104bc8f2
-- title:
--   Standard Monomial Space: proj claim A
-- statement:
--   The Standard Monomial Space construction uses the proj claim A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2401-L2476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2401-L2476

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_claimA [NeZero r] {K : ℕ} [NeZero K] (O : Type) [CommRing O] [IsDomain O]
    (m : ℤ → ℤ) (th o : ℤ → ℝ)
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
        ⨆ q ∈ segPPB F j K m th B, jointType (KK O) (segLL F j) q.1 q.2})
    (f₀ : MvPolynomial (Fin (segN F j) × Fin (r + K)) O) :
    f₀ ∈ XXZ O (segPairs F j K m th o) ↔ MvPolynomial.map (algebraMap O (KK O)) f₀ ∈
      ⨆ q ∈ segPairs F j K m th o, jointType (KK O) (segLL F j) q.1 q.2 := by sorry
