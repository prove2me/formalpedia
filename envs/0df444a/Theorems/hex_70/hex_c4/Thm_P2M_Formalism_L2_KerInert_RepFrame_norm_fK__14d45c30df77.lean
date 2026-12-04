-- Prove2me | Theorems.hex_70.hex_c4.Thm_P2M_Formalism_L2_KerInert_RepFrame_norm_fK__14d45c30df77
-- name    : P2M_Formalism_L2_KerInert_RepFrame_norm_fK__14d45c30df77
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:54:43.754221+00:00
-- url     : https://prove2.me/theorems/70c4bb4d-3d18-594f-a354-e8a52d2764a3
-- title:
--   P2 M Formalism L2 Ker Inert Rep Frame norm f K  14d45c30df77: P2 M Formalism L2 Ker Inert Rep Frame norm f K  14d45c30df77
-- statement:
--   The P2 M Formalism L2 Ker Inert Rep Frame norm f K  14d45c30df77 construction uses the P2 M Formalism L2 Ker Inert Rep Frame norm f K  14d45c30df77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L1095-L1106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L1095-L1106

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_16.hex_6f.Thm_Formalism_L2_G_Pend_dualT
import Theorems.hex_69.hex_c9.Thm_Formalism_L2_G_Pend_mAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top Formalism.L2.KerInert.K1
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp Frm invF zOfX tw mAt rank_eq mAt_mul Pi Qi dualT)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {p : ℕ} [Fact p.Prime] (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : Formalism.L2.G.Pend.CEmbC X.G)
  (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (lam : Qbar →+* ℂ_[p])
  (M : ∀ j, X.Lt j → ∀ v : X.Pl, Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
  {j : ℕ} {L0 : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j L0 La') {r : ℕ}
  (b : Fin r → Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj j).m + 1)) D.host.E)
  (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v)
  (twK : ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)), X.G.P.Qq v →+* MaximalUnramifiedExtension p) (wK : WW p →+* MaximalUnramifiedExtension p)
  (hρ : ∀ v s x, lamC lam (embT D (pos ⟨v, s⟩) x) = twE X E v s (ρ v (if IsOddPos s then D.host.conj x else x)))
  (htwK : ∀ v s x, ((twK v s x : MaximalUnramifiedExtension p) : ℂ_[p]) = twE X E v s x)
  (hwK : ∀ w, ((wK w : MaximalUnramifiedExtension p) : ℂ_[p]) = wE p w)
include htwK

theorem P2M_Formalism_L2_KerInert_RepFrame_norm_fK__14d45c30df77 (hconj : ∀ x, D.host.conj (D.host.conj x) = x) (hwn : ∀ w, ‖((wK w : MaximalUnramifiedExtension p) : ℂ_[p])‖ ≤ 1)
    (hint' : ∀ (i : Fin r) (v : X.Pl) (s : Fin (X.G.P.n' v)) (b1 : Fin ((X.Pj (j + 1)).m + 1)) (a1 : Fin ((X.Pj j).m + 1)),
      ‖twE X E v s (∑ B, ∑ A, ρ v (b i B A) * Gm X M φ v A a1 * Gpi X M φ v b1 B)‖ ≤ 1)
    (e : X.EA j) (i : Fin r) : ‖fK' X D M φ b ρ twK wK e i‖ ≤ 1 := by sorry

alias «Formalism».«L2».«KerInert».«RepFrame».«norm_fK'» := P2M_Formalism_L2_KerInert_RepFrame_norm_fK__14d45c30df77
