-- Prove2me | Theorems.hex_63.hex_de.Thm_GlobalTheory_DiscSpec_isCsd_of_isSpehOf
-- name    : GlobalTheory.DiscSpec.isCsd_of_isSpehOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:34:48.832322+00:00
-- url     : https://prove2.me/theorems/63def789-2796-53f5-b978-1a848b8bfdce
-- title:
--   Disc Spec: is Csd of is Speh Of
-- statement:
--   The Disc Spec construction uses the is Csd of is Speh Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsNormalisedThetaSub.lean#L617-L622
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsNormalisedThetaSub.lean#L617-L622

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_0c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GlRelNegTAndQdet
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped ContDiff

theorem GlobalTheory.DiscSpec.isCsd_of_isSpehOf (H : GlobalTheory.Published.DiscreteSpectrumGL) {E : Type} [Field E] [NumberField E]
    [IsCMField E] {N a d : ℕ} (hN : 1 ≤ N) {V : Submodule ℂ (GlobalTheory.CuspRep.Sm E N)} (hV : GlobalTheory.UnitaryBC.IsDiscrete V)
    (hc : GlobalTheory.UnitaryBC.IsCsdGL V) {π : GlobalTheory.CuspRep.CuspSub E a} (hπ : GlobalTheory.DiscSpec.IsNormalised π)
    (h : GlobalTheory.DiscSpec.IsSpehOf V π d) : π.IsCsd := by sorry
