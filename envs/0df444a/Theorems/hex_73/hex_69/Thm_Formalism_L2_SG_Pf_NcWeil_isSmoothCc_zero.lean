-- Prove2me | Theorems.hex_73.hex_69.Thm_Formalism_L2_SG_Pf_NcWeil_isSmoothCc_zero
-- name    : Formalism.L2.SG.Pf.NcWeil.isSmoothCc_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:55:45.726435+00:00
-- url     : https://prove2.me/theorems/73690043-e17e-5f40-bdb1-6faa5cb54d40
-- title:
--   Nc Weil: is Smooth Cc zero
-- statement:
--   The Nc Weil construction uses the is Smooth Cc zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SiegelWeilNarrowOfWide.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SiegelWeilNarrowOfWide.lean#L57-L58

import Mathlib
import Definitions.hex_46.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcWeil
import Definitions.hex_4c.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SiegelWeilNarrowOfWide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcWeil
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.UnusedSlot34 Formalism.L2.SG.Volumes NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n M : ℕ}

theorem Formalism.L2.SG.Pf.NcWeil.isSmoothCc_zero : IsSmoothCc F E (fun _ : Fin n → Fin M → Ainf F ⊗[F] E => (0 : ℂ)) := by sorry
