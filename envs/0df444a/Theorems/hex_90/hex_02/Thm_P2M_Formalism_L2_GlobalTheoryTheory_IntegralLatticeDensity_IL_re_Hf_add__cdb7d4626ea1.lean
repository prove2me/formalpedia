-- Prove2me | Theorems.hex_90.hex_02.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_re_Hf_add__cdb7d4626ea1
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_re_Hf_add__cdb7d4626ea1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:58:14.188029+00:00
-- url     : https://prove2.me/theorems/9002074a-fcf3-5663-8267-eb2970ecef35
-- title:
--   P2 M Formalism L2 Global Theory Theory Integral Lattice Density IL re Hf add  cdb7d4626ea1: P2 M Formalism L2 Global Theory Theory Integral Lattice Density IL re Hf add  cdb7d4626ea1
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Integral Lattice Density IL re Hf add  cdb7d4626ea1 construction uses the P2 M Formalism L2 Global Theory Theory Integral Lattice Density IL re Hf add  cdb7d4626ea1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L165-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L165-L170

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}

theorem P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_re_Hf_add__cdb7d4626ea1 (T : Tor D) (z x : VC D N N') :
    (Hf D T (z + x) (z + x)).re =
      (Hf D T z z).re + 2 * (Hf D T z x).re + (Hf D T x x).re := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«IntegralLatticeDensity».«IL».«re_Hf_add'» := P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_re_Hf_add__cdb7d4626ea1
