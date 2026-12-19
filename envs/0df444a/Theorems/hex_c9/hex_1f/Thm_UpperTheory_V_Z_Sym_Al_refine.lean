-- Prove2me | Theorems.hex_c9.hex_1f.Thm_UpperTheory_V_Z_Sym_Al_refine
-- name    : UpperTheory.V.Z.Sym.Al.refine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T15:18:38.385417+00:00
-- url     : https://prove2.me/theorems/c91f1bdb-825c-54b7-b06c-19c1d74d70a7
-- title:
--   Al: refine
-- statement:
--   The Al construction uses the refine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/SmoothDepth/OpenLevelSubgroups/Refine.lean#L109-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/SmoothDepth/OpenLevelSubgroups/Refine.lean#L109-L178

import Definitions.hex_fa.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_ContCoef
import Definitions.hex_3d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_SecMemLev
import Definitions.hex_d2.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_AfFin
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_ExistsOpen
import Definitions.hex_e1.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_ExtChar
import Definitions.hex_88.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_UnrSmooth
import Definitions.hex_97.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvalueSecond
import Definitions.hex_97.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_Refine
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_63.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_iw
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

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

theorem UpperTheory.V.Z.Sym.Al.refine :
    ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (R : Representation ℂ (InfinitePlace L → GL (Fin 2) ℂ) V) (U : Subgroup (UA L 2)), IsLevel U →
        ∀ S : Finset (Plc L), Places (S : Set (Plc L)) → (∀ w ∈ S, locU 2 w ⊓ Kall L 2 ≤ U) →
        ∀ (b : ∀ w : Plc L, (Kw w)ˣ →* ℂˣ) (φ : UA L 2 → V), φ ≠ 0 → IsAF R (lev U S iw) φ → (∀ w ∈ S, EigS φ w (iw w) (b w)) →
        ∃ (φ' : UA L 2 → V) (ψ : ∀ w : Plc L, Fin 2 → (Kw w)ˣ →* ℂˣ), φ' ≠ 0 ∧ IsAF R (lev U S iw) φ' ∧
          ∀ w ∈ S, (∀ i, ∀ u ∈ Hi.Uo (Kw w), ψ w i u = 1) ∧ ψ w 0 / ψ w 1 = b w ∧ EigT φ' w (iw w) (ψ w) := by sorry
