-- Prove2me | Theorems.hex_78.hex_22.Thm_Formalism_L2_SG_Pf_LocTr_single_at_ne
-- name    : Formalism.L2.SG.Pf.LocTr.single_at_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:55:56.915053+00:00
-- url     : https://prove2.me/theorems/7822c503-b169-5dd9-a634-e7b11ef87f65
-- title:
--   Loc Tr: single at ne
-- statement:
--   The Loc Tr construction uses the single at ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocTrDual.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocTrDual.lean#L80-L84

import Mathlib
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
import Definitions.hex_6d.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiffGenLoc
import Definitions.hex_bb.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocTrDual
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
open Classical

theorem Formalism.L2.SG.Pf.LocTr.single_at_ne (y : Fv F v) {w : HeightOneSpectrum (𝓞 F)} (h : w ≠ v) : (singleV F v y) w = 0 := by sorry
