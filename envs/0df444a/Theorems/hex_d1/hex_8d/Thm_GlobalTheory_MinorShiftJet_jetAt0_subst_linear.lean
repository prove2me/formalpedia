-- Prove2me | Theorems.hex_d1.hex_8d.Thm_GlobalTheory_MinorShiftJet_jetAt0_subst_linear
-- name    : GlobalTheory.MinorShiftJet.jetAt0_subst_linear
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:16:25.730752+00:00
-- url     : https://prove2.me/theorems/d18daf21-c175-4cc9-ba15-e34ebda34956
-- title:
--   Minor Shift Jet: jet At0 subst linear
-- statement:
--   The Minor Shift Jet construction uses the jet At0 subst linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubstSame.lean#L218-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubstSame.lean#L218-L245

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {k : Type} [CommRing k]
variable {K : Type} [Field K]

theorem GlobalTheory.MinorShiftJet.jetAt0_subst_linear {σ τ : Type} [Fintype σ] [Fintype τ] (M : σ → τ → K) (Q : MvPolynomial τ K)
    (G : MvPowerSeries σ K) :
    jetAt0 Q (subst (fun s => ∑ t, M s t • (X t : MvPowerSeries τ K)) G) =
      jetAt0 (MvPolynomial.aeval (fun t => ∑ s, MvPolynomial.C (M s t) * MvPolynomial.X s) Q) G := by sorry
