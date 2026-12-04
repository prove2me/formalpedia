-- Prove2me | Theorems.hex_a6.hex_7f.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_galE_sigmaOf
-- name    : Formalism.L2.KerInert.IntegralOrthonormalChange.galE_sigmaOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:45:02.337481+00:00
-- url     : https://prove2.me/theorems/a67f0bf0-1081-56de-9c26-21b4facf659f
-- title:
--   Integral Orthonormal Change: gal E sigma Of
-- statement:
--   The Integral Orthonormal Change construction uses the gal E sigma Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntBasis.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntBasis.lean#L59-L61

import Definitions.hex_2e.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBasis
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_20.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntRing
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Theorems.hex_4d.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_galE_sigmaOf
import Theorems.hex_97.hex_a8.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorLiftingHypotheses_galE_sigmaOf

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
open Formalism.L2.KerInert.IntegralOrthonormalChange
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.IntegralOrthonormalChange.galE_sigmaOf (D : D7) (g : D.R.GG) :
    D.host.galE (D.host.sigmaOf g) = g := by sorry
