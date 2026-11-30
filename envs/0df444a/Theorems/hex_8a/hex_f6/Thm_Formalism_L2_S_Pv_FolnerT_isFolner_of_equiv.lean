-- Prove2me | Theorems.hex_8a.hex_f6.Thm_Formalism_L2_S_Pv_FolnerT_isFolner_of_equiv
-- name    : Formalism.L2.S.Pv.FolnerT.isFolner_of_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:41:58.495182+00:00
-- url     : https://prove2.me/theorems/8af6bc6e-b14c-4205-acf9-a580ed0070c0
-- title:
--   Folner T: is Folner of equiv
-- statement:
--   The Folner T construction uses the is Folner of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/IsFolnerOfEquiv.lean#L75-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/IsFolnerOfEquiv.lean#L75-L106

import Mathlib
import Definitions.hex_44.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerAbs
import Definitions.hex_98.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_IsFolnerOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Measure Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.FolnerT
open Formalism.L2.SG.Pf.EnergyAbs
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]

theorem Formalism.L2.S.Pv.FolnerT.isFolner_of_equiv (Φ : G ≃* H) (hΦ : Continuous Φ) (hΦ' : Continuous Φ.symm) {S : Set H} {μ : Measure H}
    (hμ : IsHaarSub S μ) (hF : IsFolner (Φ ⁻¹' S) (μ.map Φ.symm)) : IsFolner S μ := by sorry
