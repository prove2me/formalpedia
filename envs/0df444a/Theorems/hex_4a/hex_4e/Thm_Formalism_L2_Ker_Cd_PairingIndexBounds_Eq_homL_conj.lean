-- Prove2me | Theorems.hex_4a.hex_4e.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_homL_conj
-- name    : Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.homL_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T12:09:58.75226+00:00
-- url     : https://prove2.me/theorems/4a4e9ab3-8638-53b4-bd1c-46e17df1802a
-- title:
--   Eq: hom L conj
-- statement:
--   The Eq construction uses the hom L conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/MemSmulLat.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/MemSmulLat.lean#L18-L32

import Definitions.hex_4b.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_GMConjTranspose
import Definitions.hex_0c.hex_20.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemSmulLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : Car}

theorem Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.homL_conj {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E)
    (h1 : (letI := D.host.cmStar; star γ * γ) = 1) {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {A : Matrix (Fin N') (Fin N) D.host.E}
    (hA : A ∈ TaylorLogMetric.homL D L L') :
    (letI := D.host.cmStar; γ' * A * star γ) ∈ TaylorLogMetric.homL D (SDLat.smulLat γ L) (SDLat.smulLat γ' L') := by sorry
