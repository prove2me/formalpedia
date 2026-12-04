-- Prove2me | Theorems.hex_b5.hex_c3.Thm_Formalism_L2_KerInert_JetIntegrality_jets_core
-- name    : Formalism.L2.KerInert.JetIntegrality.jets_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:18:51.09588+00:00
-- url     : https://prove2.me/theorems/b5c37910-fb0f-5c64-90bb-7fb61996b06c
-- title:
--   Jet Integrality: jets core
-- statement:
--   The Jet Integrality construction uses the jets core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L497-L544
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L497-L544

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.JetIntegrality
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity

theorem Formalism.L2.KerInert.JetIntegrality.jets_core {D : D7} {N N' : ℕ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (lam : Qbar →+* ℂ_[p])
    (Λ : AddSubgroup ℂ) (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p]) {r : ℕ}
    (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (Y : Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E))
    (hb : LocBasis D p Y b) (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p])
    (hu : IsIntP ((C.u : ℂ_[p]ˣ) : ℂ_[p]))
    (hl1 : PowerSeries.constantCoeff (dX (flog (C • wModel lam Λ) wq)) = 1)
    (hlI : ∀ n, IsIntP (PowerSeries.coeff n (dX (flog (C • wModel lam Λ) wq))))
    (he1 : PowerSeries.constantCoeff (ePhi1 lam Λ C wq) = 1)
    (heJ : ∀ n, IsIntP (PowerSeries.constantCoeff ((dYu C (C • wModel lam Λ) wq)^[n] (ePhi1 lam Λ C wq))))
    (hV : IntegralMv (atLog D lam Λ C wq b F * ePh lam Λ C wq r)) : JetsInt D lam Y F := by sorry
