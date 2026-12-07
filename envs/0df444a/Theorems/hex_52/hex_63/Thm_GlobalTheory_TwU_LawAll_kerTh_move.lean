-- Prove2me | Theorems.hex_52.hex_63.Thm_GlobalTheory_TwU_LawAll_kerTh_move
-- name    : GlobalTheory.TwU.LawAll.kerTh_move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:40:21.49748+00:00
-- url     : https://prove2.me/theorems/5263e489-3009-55ad-b74e-c6a60e54d1d6
-- title:
--   Law All: ker Th move
-- statement:
--   The Law All construction uses the ker Th move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L558-L575
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L558-L575

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Theorems.hex_6e.hex_3b.Thm_GlobalTheory_TwU_KerMove_kerTh_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TwU.LawAll.kerTh_move (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ)
    (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ) {a b : ℕ} (N : Submodule (𝓞 D.host.E) (Fin a → D.host.E)) (N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E))
    (Ξ Ξg : Formalism.L2.Col.HomE D.host.E a b → ℂ)
    (e : Matrix (Fin a) (Fin a) D.host.E) (cΞ : ℂ)
    (hI : kerTh B χ SS cl (SDLat.smulLat e N) (SDLat.smulLat (1 : Matrix (Fin b) (Fin b) D.host.E) N')
      (fun x => cΞ * Ξ (Matrix.toLin' (star (1 : Matrix (Fin b) (Fin b) D.host.E)) ∘ₗ x ∘ₗ Matrix.toLin' e)) =
      TaylorLogMetric.pull D B.tor e 1 (kerTh B χ SS cl N N' (fun x => cΞ * Ξ x))) (hXi : ∀ x, Ξg x = cΞ * Ξ (x ∘ₗ Matrix.toLin' e))
    (z : TaylorLogMetric.VC D a b) :
    kerTh B χ SS cl (SDLat.smulLat e N) N' Ξg z =
      cΞ * kerTh B χ SS cl N N' Ξ (Formalism.L2.KerInert.tPull D (TaylorLogMetric.tor0 D cc δ) e (1 : Matrix (Fin b) (Fin b) D.host.E) z) := by sorry
