-- Prove2me | Theorems.hex_b1.hex_f1.Thm_Formalism_IndefR_Fock_IoExist_sum_fin_trunc_top
-- name    : Formalism.IndefR.Fock.IoExist.sum_fin_trunc_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:56:49.939561+00:00
-- url     : https://prove2.me/theorems/b1f1da7d-1c6c-56fd-aa9b-1eccc5502dfc
-- title:
--   Io Exist: sum fin trunc top
-- statement:
--   The Io Exist construction uses the sum fin trunc top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L781-L798
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L781-L798

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}

theorem Formalism.IndefR.Fock.IoExist.sum_fin_trunc_top {R : Type*} [AddCommMonoid R] {N k : ℕ} (hk : k ≤ N) (f : Fin N → R)
    (hf : ∀ i : Fin N, (i : ℕ) < N - k → f i = 0) : ∑ i, f i = ∑ j : Fin k, f ⟨N - k + j, by omega⟩ := by sorry
