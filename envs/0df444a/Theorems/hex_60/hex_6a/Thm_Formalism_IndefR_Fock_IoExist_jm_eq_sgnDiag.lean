-- Prove2me | Theorems.hex_60.hex_6a.Thm_Formalism_IndefR_Fock_IoExist_jm_eq_sgnDiag
-- name    : Formalism.IndefR.Fock.IoExist.jm_eq_sgnDiag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:03:17.488292+00:00
-- url     : https://prove2.me/theorems/606a56a9-8779-54f1-b5f9-8e1eee1b7794
-- title:
--   Io Exist: jm eq sgn Diag
-- statement:
--   The Io Exist construction uses the jm eq sgn Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L316-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L316-L321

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

theorem Formalism.IndefR.Fock.IoExist.jm_eq_sgnDiag (p : D.what₂.Tau → ℕ) (τ : D.what₂.Tau) (ε : Fin m → Bool)
    (hε : ∀ i, ε i = decide ((i : ℕ) < p τ)) : Formalism.REAL.Jm ε = sgnDiag p τ := by sorry
