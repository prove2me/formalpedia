-- Prove2me | Theorems.hex_5a.hex_d2.Thm_Formalism_L2_SG_Pf_haarOnSet_isHaar_inst
-- name    : Formalism.L2.SG.Pf.haarOnSet_isHaar_inst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:10:31.9914+00:00
-- url     : https://prove2.me/theorems/5ad22210-7259-4704-9d92-359eaee0cbaa
-- title:
--   Pf: haar On Set is Haar inst
-- statement:
--   The Pf construction uses the haar On Set is Haar inst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/HaarOn.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/HaarOn.lean#L119-L123

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
variable (I : Formalism.MainNotions.S.AutInst)

theorem Formalism.L2.SG.Pf.haarOnSet_isHaar_inst (H : Subgroup I.Ginf) (hH : IsClosed (H : Set I.Ginf)) (μ : Measure I.Ginf)
    (h : Formalism.L2.SG.HidaSetting.IsHaarOnSet I (H : Set I.Ginf) μ) :
    (μ.comap ((↑) : H → I.Ginf)).IsHaarMeasure ∧ (∀ K : Set I.Ginf, IsCompact K → μ K < ⊤) ∧
      ∀ U : Set I.Ginf, IsOpen U → (U ∩ (H : Set I.Ginf)).Nonempty → 0 < μ U := by sorry
