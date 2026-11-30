-- Prove2me | Theorems.hex_9f.hex_3e.Thm_Formalism_L2_SG_Pf_MassDataX_SDL_oev_alg
-- name    : Formalism.L2.SG.Pf.MassDataX.SDL.oev_alg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:33:50.032176+00:00
-- url     : https://prove2.me/theorems/9f3e8a78-2f52-5bf2-b862-8bcceee10f21
-- title:
--   SDL: oev alg
-- statement:
--   The SDL construction uses the oev alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MassDataXSDLoc.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MassDataXSDLoc.lean#L65-L69

import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_d8.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SelfDualLoc
import Definitions.hex_f9.hex_84.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InclR
import Definitions.hex_c0.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXSDLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX Formalism.L2.SG.Pf.MassDataX.SDL
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.SG.Pf.MassDataX.SDL.oev_alg (c : v.adicCompletionIntegers F) : ((c : Fv F v) ⊗ₜ[F] (1 : E)) ∈ OEv (E := E) v := by sorry
