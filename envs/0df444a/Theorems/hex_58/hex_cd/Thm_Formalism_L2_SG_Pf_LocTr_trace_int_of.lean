-- Prove2me | Theorems.hex_58.hex_cd.Thm_Formalism_L2_SG_Pf_LocTr_trace_int_of
-- name    : Formalism.L2.SG.Pf.LocTr.trace_int_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:34:35.826126+00:00
-- url     : https://prove2.me/theorems/58cd54c4-b606-5182-bda9-0869e4afbf87
-- title:
--   Loc Tr: trace int of
-- statement:
--   The Loc Tr construction uses the trace int of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocTrDual.lean#L121-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocTrDual.lean#L121-L141

import Mathlib
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
import Definitions.hex_6d.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiffGenLoc
import Definitions.hex_bb.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocTrDual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors WithZero
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocTr
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.SG.Pf.LocTr.trace_int_of (q : F)
    (h : ∀ d0 ∈ differentIdeal ℤ (𝓞 F), q * algebraMap (𝓞 F) F d0 ∈ (algebraMap (𝓞 F) F).range) :
    ∃ n : ℤ, Algebra.trace ℚ F q = n := by sorry
