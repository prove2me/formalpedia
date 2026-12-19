-- Prove2me | Theorems.hex_5e.hex_30.Thm_P2M_UpperTheory_V_Z_Win_A4_safe4__dabf33dcf8af
-- name    : P2M_UpperTheory_V_Z_Win_A4_safe4__dabf33dcf8af
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T03:16:22.969228+00:00
-- url     : https://prove2.me/theorems/5e30f7d0-8155-57b5-8cef-be4a07bea045
-- title:
--   P2 M Upper Theory V Z Win A4 safe4  dabf33dcf8af: P2 M Upper Theory V Z Win A4 safe4  dabf33dcf8af
-- statement:
--   The P2 M Upper Theory V Z Win A4 safe4  dabf33dcf8af construction uses the P2 M Upper Theory V Z Win A4 safe4  dabf33dcf8af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/AdmissibleLevelRestriction/UnlAllOf.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/AdmissibleLevelRestriction/UnlAllOf.lean#L41-L44

import Definitions.hex_b8.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_TeichNotLt
import Definitions.hex_8e.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_UnlPlace
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PolarizedLinkage_FlagLaws
import Definitions.hex_a1.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_UnlOfOne
import Definitions.hex_39.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_SplitIrr
import Definitions.hex_1d.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_PotQOf
import Definitions.hex_20.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_UnlAllOf
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Win UpperTheory.V.Z.Win.A4

theorem P2M_UpperTheory_V_Z_Win_A4_safe4__dabf33dcf8af {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c) (hD : D.Good)
    (N : ℕ) (hN : 1 ≤ N) (h1 : Af.KillsMu N D.ψ) (h2 : Af.KillsMu N D.ξ) (h3 : Af.KillsMu N D.om) (r : G ℚ Ω →* M4 (PadicAlgCl l))
    (hr : D.EPt r) : SafeRA l N ![(D.e : ℤ) + 1, D.e, 1, 0] r.toHomUnits := by sorry

alias «UpperTheory».«V».«Z».«Win».«A4».«safe4'» := P2M_UpperTheory_V_Z_Win_A4_safe4__dabf33dcf8af
