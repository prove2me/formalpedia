-- Prove2me | Theorems.hex_4f.hex_a0.Thm_GlobalTheory_EtaAn_etEx_deg_two
-- name    : GlobalTheory.EtaAn.etEx_deg_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:47.673685+00:00
-- url     : https://prove2.me/theorems/4fa0bf25-3492-582b-acf7-3032a56c888e
-- title:
--   Eta An: et Ex deg two
-- statement:
--   The Eta An construction uses the et Ex deg two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/EtaleExtensionDegreeTwoConstants.lean#L21-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/EtaleExtensionDegreeTwoConstants.lean#L21-L42

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsCuspFormFourClausesExplicitConstantStatement
import Definitions.hex_dc.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_LogCardComponentsLeOfRowsBoundStatement
import Definitions.hex_e5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ArchimedeanBoundTotalConstantSize
import Definitions.hex_61.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtaleExtensionDegreeTwoConstants
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtaForm GlobalTheory.EtaAn
open GlobalTheory GlobalTheory.EtaAn

theorem GlobalTheory.EtaAn.etEx_deg_two : ∀ (D : D7) (T : Top D) (h : LawsP T) (large₂ : SizeData₂ D), (2 ≤ large₂.sc.L ∧ Real.log D.R.r ≤ large₂.sc.L ∧ Real.log D.host.rdE ≤ 2 * large₂.sc.L ∧ Real.log D.R.f ≤ 2 * large₂.sc.L ∧ (∀ i, Real.log (D.host.g i) ≤ 9 * large₂.sc.L + 1) ∧ 16 ≤ D.R.f) → ∀ (DF q : ℕ) (R0 : ℝ), RunOK D.host.E D.R.r DF q R0 D.R.m → 1 ≤ q → Real.log q ≤ 70 * large₂.sc.L → ETEx h (WeightFamilies.PPv D large₂ 200000 2) (EtArch h (I2.th (E := D.host.E) q R0) (200000 * zBase large₂ ^ 2)) := by sorry
