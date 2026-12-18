-- Prove2me | Theorems.hex_d8.hex_83.Thm_UpperTheory_V_Z_Sym_Al_cof
-- name    : UpperTheory.V.Z.Sym.Al.cof
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:12:45.269013+00:00
-- url     : https://prove2.me/theorems/d883f4e6-a99f-56ac-b966-3c17bef0fda5
-- title:
--   Al: cof
-- statement:
--   The Al construction uses the cof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/SmoothDepth/OpenLevelSubgroups/ExistsOpen.lean#L162-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/SmoothDepth/OpenLevelSubgroups/ExistsOpen.lean#L162-L168

import Definitions.hex_fa.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_ContCoef
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_FinFacts
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_25.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLContinuous
import Definitions.hex_2d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaxCompactGLOfCommuteEtaleCharpolyBounded
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_ExistsOpen
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_4b.hex_0a.Thm_GlobalTheory_KeyFam_GeomInt_away
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_4d.Thm_GlobalTheory_SpreadGeneric_Near_away
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_SqZero_IsLieBasisOver_away
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL Formalism.BasicNotions
open UpperTheory.V.W (Plc Lp)
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Dict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z.Sym.Al
open UpperTheory.V.Z.Sym.Al.CofinalityAlt

theorem UpperTheory.V.Z.Sym.Al.cof :
    ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ),
        (∀ U : Subgroup (UA L n), IsOpen {x : finU L n | (x : UA L n) ∈ U} → ∃ T : Finset (Plc L), Kall L n ⊓ ⨅ w ∈ T, away n w ≤ U) ∧
        IsLevel (Kall L n) ∧ (∀ U : Subgroup (UA L n), IsLevel U → ∀ S V, IsLevel (lev U S V)) ∧
        ∀ U : Subgroup (UA L n), IsLevel U → ∀ᶠ w : Plc L in Filter.cofinite, locU n w ⊓ Kall L n ≤ U := by sorry
