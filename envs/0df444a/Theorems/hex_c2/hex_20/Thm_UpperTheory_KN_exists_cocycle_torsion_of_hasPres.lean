-- Prove2me | Theorems.hex_c2.hex_20.Thm_UpperTheory_KN_exists_cocycle_torsion_of_hasPres
-- name    : UpperTheory.KN.exists_cocycle_torsion_of_hasPres
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:59:36.768476+00:00
-- url     : https://prove2.me/theorems/c2205ae6-94c2-46d7-830a-7ad1073a9470
-- title:
--   KN: exists cocycle torsion of has Pres
-- statement:
--   The KN construction uses the exists cocycle torsion of has Pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsCocycleTorsionOfHasPres.lean#L8-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsCocycleTorsionOfHasPres.lean#L8-L42

import Mathlib
import Definitions.hex_53.hex_01.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPres
import Definitions.hex_09.hex_58.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsPowUniformizerSmulEqZeroQuotientLattice
import Definitions.hex_3c.hex_9b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_IsLocallyConstantTorsionPushOfContinuous
import Definitions.hex_90.hex_dd.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsCocycleTorsionOfHasPres
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct UpperTheory.KN

theorem UpperTheory.KN.exists_cocycle_torsion_of_hasPres :
    ∀ {G O LL : Type} [Group G] [TopologicalSpace G] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field LL]
      [TopologicalSpace LL] [IsTopologicalRing LL] [Algebra O LL] [IsFractionRing O LL] (hinj : Function.Injective (algebraMap O LL))
      (lam : O) {Xs : Type} {n k : ℕ} (N : Xs → (G →* Matrix (Fin n) (Fin n) O)) (M : G →* Matrix (Fin k) (Fin k) O)
      (f : G → (Fin k → LL) ⧸ stdG O LL k), Irreducible lam → IsOpen (Set.range (algebraMap O LL)) →
      (∀ x, Continuous fun g => (N x g).map (algebraMap O LL)) →
      HasPres LL N (Q := (Fin k → LL) ⧸ stdG O LL k) (fun g => actD (stdLatG hinj M) g) f →
      ∃ a : ℕ, f ∈ divisibleCocycles (stdLatG hinj M) ∧ ∀ g, lam ^ a • f g = 0 := by sorry
