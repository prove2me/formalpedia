-- Prove2me | Theorems.hex_50.hex_13.Thm_UpperTheory_V_Af_sat_of_isotypic
-- name    : UpperTheory.V.Af.sat_of_isotypic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:15:27.244031+00:00
-- url     : https://prove2.me/theorems/5013d9cf-fde9-53be-aab6-4aa0f087cbee
-- title:
--   Af: sat of isotypic
-- statement:
--   The Af construction uses the sat of isotypic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SatOfFixed.lean#L103-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SatOfFixed.lean#L103-L113

import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAveragingProjection
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_54.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SatOfFixed
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.V.Af.sat_of_isotypic (hS : SatLoc) {n M : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) (Af F)) V) (hρ : HasFixed ρ (KLev F n M)) (w : HeightOneSpectrum (𝓞 F))
    (hw : (M : 𝓞 F) ∉ w.asIdeal) (σ : SmIrr (GL (Fin n) (w.adicCompletion F))) (hi : LocIsotypic ρ w σ) :
    ∃ B, GlobalTheory.LFun.HasSatGL w (ρ.comp (locGL F n w)) B := by sorry
