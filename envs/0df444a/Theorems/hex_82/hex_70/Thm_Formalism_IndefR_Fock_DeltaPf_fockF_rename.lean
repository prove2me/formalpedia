-- Prove2me | Theorems.hex_82.hex_70.Thm_Formalism_IndefR_Fock_DeltaPf_fockF_rename
-- name    : Formalism.IndefR.Fock.DeltaPf.fockF_rename
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:35:35.138179+00:00
-- url     : https://prove2.me/theorems/8270c095-46c9-5e21-bfc1-190d3b2a33e2
-- title:
--   Delta Pf: fock F rename
-- statement:
--   The Delta Pf construction uses the fock F rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L34-L46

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

theorem Formalism.IndefR.Fock.DeltaPf.fockF_rename {σ τ : Type*} {i : σ → τ} (hi : Function.Injective i) (f g : MvPolynomial σ ℂ) :
    fockF (rename i f) (rename i g) = fockF f g := by sorry
