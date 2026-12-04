-- Prove2me | Theorems.hex_ad.hex_3b.Thm_Formalism_IndefR_Fock_IoExist_kAt_props
-- name    : Formalism.IndefR.Fock.IoExist.kAt_props
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:15:33.224258+00:00
-- url     : https://prove2.me/theorems/ad3bafe9-d3b5-53cd-9b09-014836276220
-- title:
--   Io Exist: k At props
-- statement:
--   The Io Exist construction uses the k At props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L323-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L323-L331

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
variable {m : ℕ}

theorem Formalism.IndefR.Fock.IoExist.kAt_props (p : D.what₂.Tau → ℕ) (τ : D.what₂.Tau) (ε : Fin m → Bool) (hε : ∀ i, ε i = decide ((i : ℕ) < p τ))
    (k : Matrix (Fin m) (Fin m) ℂ) (hk : k ∈ Formalism.REAL.Kset ε) (τ' : D.what₂.Tau) :
    kAt τ k τ' * sgnDiag p τ' = sgnDiag p τ' * kAt τ k τ' ∧ kAt τ k τ' ∈ Matrix.unitaryGroup (Fin m) ℂ := by sorry
