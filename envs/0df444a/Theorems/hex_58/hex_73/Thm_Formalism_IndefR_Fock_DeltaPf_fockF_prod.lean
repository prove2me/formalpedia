-- Prove2me | Theorems.hex_58.hex_73.Thm_Formalism_IndefR_Fock_DeltaPf_fockF_prod
-- name    : Formalism.IndefR.Fock.DeltaPf.fockF_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:09:43.815185+00:00
-- url     : https://prove2.me/theorems/587305d2-4665-5f00-8527-8fba1d8b7061
-- title:
--   Delta Pf: fock F prod
-- statement:
--   The Delta Pf construction uses the fock F prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L140-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L140-L150

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL

theorem Formalism.IndefR.Fock.DeltaPf.fockF_prod {ι σ : Type*} (s : Finset ι) (A : ι → Set σ) (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (P : ι → MvPolynomial σ ℂ) (hP : ∀ i, P i ∈ supported ℂ (A i)) :
    fockF (∏ i ∈ s, P i) (∏ i ∈ s, P i) = ∏ i ∈ s, fockF (P i) (P i) := by sorry
