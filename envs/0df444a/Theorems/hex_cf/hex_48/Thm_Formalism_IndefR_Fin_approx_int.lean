-- Prove2me | Theorems.hex_cf.hex_48.Thm_Formalism_IndefR_Fin_approx_int
-- name    : Formalism.IndefR.Fin.approx_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:56:50.26832+00:00
-- url     : https://prove2.me/theorems/cf48bcfc-8502-51c5-84a1-dc8318f2cc45
-- title:
--   Fin: approx int
-- statement:
--   The Fin construction uses the approx int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemSplit.lean#L98-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemSplit.lean#L98-L155

import Definitions.hex_05.hex_22.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemOrth
import Definitions.hex_f3.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCoreApprox
import Definitions.hex_f6.hex_ab.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DecompositionAlmostEverywhere
import Definitions.hex_1e.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 800000

theorem Formalism.IndefR.Fin.approx_int (v : HeightOneSpectrum (𝓞 D.host.F)) (ι : D.host.E →ₐ[D.host.F] v.adicCompletion D.host.F)
    {z : Af D.host.F ⊗[D.host.F] D.host.E} (hz : z ∈ intAE D) :
    ∃ y : 𝓞 D.host.E, Valued.v (compV v ι z - ι (y : D.host.E)) < 1 ∧
      Valued.v (compV v ι (cF D z) - ι (star (y : D.host.E))) < 1 := by sorry
