-- Prove2me | Theorems.hex_83.hex_81.Thm_P2M_Formalism_L2_G_Cmp_dw_HtenW__de54c194f13c
-- name    : P2M_Formalism_L2_G_Cmp_dw_HtenW__de54c194f13c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:42.721825+00:00
-- url     : https://prove2.me/theorems/83810087-0c9a-587e-8cce-ac13fafe2200
-- title:
--   P2 M Formalism L2 G Cmp dw Hten W  de54c194f13c: P2 M Formalism L2 G Cmp dw Hten W  de54c194f13c
-- statement:
--   The P2 M Formalism L2 G Cmp dw Hten W  de54c194f13c construction uses the P2 M Formalism L2 G Cmp dw Hten W  de54c194f13c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/DeterminantTwistRowActionMem.lean#L73-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/DeterminantTwistRowActionMem.lean#L73-L88

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.L2.G.Model

theorem P2M_Formalism_L2_G_Cmp_dw_HtenW__de54c194f13c {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf]
    (hinj : Function.Injective (algebraMap O Kf)) {n' m : ℕ}
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (hdom : ∀ s, Antitone (lamAt lam0 s))
    (g : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : ∀ s, IsUnit (g s).det)
    (Λ Λ' : Fin n' → Submodule O (Fin (m + 1) → Kf)) (hΛ : ∀ s, IsLattice O (Λ s))
    (hΛ' : ∀ s, Λ' s = (Λ s).map ((Matrix.mulVecLin (g s)).restrictScalars O))
    (z : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) (hz : z ∈ HtenW O lam0 Λ) :
    je_rho Kf lam0 g z ∈ HtenW O lam0 Λ' := by sorry

alias «Formalism».«L2».«G».«Cmp».«dw_HtenW'» := P2M_Formalism_L2_G_Cmp_dw_HtenW__de54c194f13c
