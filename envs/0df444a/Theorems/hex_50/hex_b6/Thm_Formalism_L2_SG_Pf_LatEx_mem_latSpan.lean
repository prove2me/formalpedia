-- Prove2me | Theorems.hex_50.hex_b6.Thm_Formalism_L2_SG_Pf_LatEx_mem_latSpan
-- name    : Formalism.L2.SG.Pf.LatEx.mem_latSpan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:02:24.682815+00:00
-- url     : https://prove2.me/theorems/50b66d09-417c-53b5-813c-971091c04781
-- title:
--   Lat Ex: mem lat Span
-- statement:
--   The Lat Ex construction uses the mem lat Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LatExists.lean#L85-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LatExists.lean#L85-L110

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_6d.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsDefs
import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsSat
import Definitions.hex_c3.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsDiff
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_8b.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TameSurjectivity_RecUnram
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fe.hex_20.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsVecOfHermRep
import Definitions.hex_24.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLand
import Definitions.hex_53.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LatEx
open Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem Formalism.L2.SG.Pf.LatEx.mem_latSpan {r : ℕ} (c : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (v : Fin r → S.V)
    (y : S.V) : y ∈ latSpan c v ↔ ∃ x : Fin r → E, (∀ i, x i ∈ c i) ∧ y = ∑ i, x i • v i := by sorry
