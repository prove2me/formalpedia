-- Prove2me | Theorems.hex_7e.hex_86.Thm_Formalism_L2_SG_Pf_LocTr_bwd
-- name    : Formalism.L2.SG.Pf.LocTr.bwd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:34:30.794312+00:00
-- url     : https://prove2.me/theorems/7e86d8fc-2434-53fc-a93d-ba026bbd2cc8
-- title:
--   Loc Tr: bwd
-- statement:
--   The Loc Tr construction uses the bwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocTrDual.lean#L162-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocTrDual.lean#L162-L202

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

theorem Formalism.L2.SG.Pf.LocTr.bwd (x : Fv F v) (hx : Formalism.L2.SG.LocVol.dV v * x ∈ v.adicCompletionIntegers F)
    (y : Fv F v) (hy : y ∈ v.adicCompletionIntegers F) (q : F)
    (hq : singleV F v (x * y) - algebraMap F (Af F) q ∈ Formalism.UG.intAd F) : ∃ n : ℤ, Algebra.trace ℚ F q = n := by sorry
