-- Prove2me | Theorems.hex_d1.hex_6d.Thm_UpperTheory_V_Loc_charDR
-- name    : UpperTheory.V.Loc.charDR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T13:15:14.979482+00:00
-- url     : https://prove2.me/theorems/d16dd6ba-2e42-58b0-bb52-0eeb929f5dac
-- title:
--   Loc: char DR
-- statement:
--   The Loc construction uses the char DR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/CharDR.lean#L42-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/CharDR.lean#L42-L67

import Definitions.hex_d1.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_Distinct
import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_47.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaSpec
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Brauer
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaDeRham
import Definitions.hex_d2.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ContinuousRankOneRep
import Definitions.hex_9a.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdCharIff
import Definitions.hex_ec.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecOfRecLiteralStatement
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_32.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeLAdicParameterAboveOfAlgebraicCharacterWD
import Definitions.hex_a0.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdeleEmbeddingExtension
import Definitions.hex_b0.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CharDR
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands GlobalTheory.Published UpperTheory.V.W UpperTheory.V.Hi
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.V.Loc.charDR :
    GlobalTheory.Mem.LiteralAutomorphy.LitN → ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] {A : ValuationSubring Ω} {w : Plc F} (h : IsPlaceOver A w), ((l : ℕ) : 𝓞 F) ∈ w.asIdeal → ∀ (ι : Qbar l ≃+* ℂ) (a : Weil h →* (w.adicCompletion F)ˣ), IsLocalArtin h a → ∀ (ω : (w.adicCompletion F)ˣ →* ℂˣ) (hh : (F →+* Qbar l) → ℤ) (ψ : ↥(Dec (F := F) A) →* (Qbar l)ˣ), OrdChar ι a ω hh ψ → DRat ι h (GlobalTheory.TripleGal.rk1 ψ) (fun τ => {hh τ}) (fun s => Polynomial.X - Polynomial.C (ω (a s) : ℂ)) ∧ PotCrys A (GlobalTheory.TripleGal.rk1 ψ) := by sorry
