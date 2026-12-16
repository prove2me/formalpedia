-- Prove2me | Theorems.hex_bc.hex_cb.Thm_GlobalTheory_TopLevelInv_omega_conj_vac_low
-- name    : GlobalTheory.TopLevelInv.omega_conj_vac_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:41:00.647482+00:00
-- url     : https://prove2.me/theorems/bccb3e5f-3c8b-570a-b51c-76410a4b714a
-- title:
--   Top Level Inv: omega conj vac low
-- statement:
--   The Top Level Inv construction uses the omega conj vac low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilConjLevelMovesVacuumByCharacter.lean#L18-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilConjLevelMovesVacuumByCharacter.lean#L18-L74

import Mathlib
import Definitions.hex_1c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOOneResGCompl
import Definitions.hex_09.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBaseIdempotentOfSplitIdempotentSumStatement
import Definitions.hex_c3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncatedConjugateFixesStandardVacuumTopPairStatement
import Definitions.hex_3a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetIdeleConjugatedTopPointEqProdLocalStatement
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopPairSourceCharProdLocalIdelesStatement
import Definitions.hex_d9.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteIdeleModulusProdLocalUnitIdelesStatement
import Definitions.hex_e9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilConjLevelMovesVacuumByCharacter
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_34.hex_fe.Thm_Formalism_IndefR_Eqv_actO_actO
import Theorems.hex_77.hex_74.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_actO_actO
import Theorems.hex_78.hex_eb.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isHalf_actO
import Theorems.hex_85.hex_5f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_actO_actO
import Theorems.hex_59.hex_f3.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_isDetAt_detAt
import Theorems.hex_98.hex_27.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_isHalf_actO
import Theorems.hex_76.hex_62.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resG_compl
import Theorems.hex_c4.hex_f6.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resG_mul
import Theorems.hex_05.hex_f6.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resG_one
import Theorems.hex_b4.hex_0b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_suppAt_resG
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_ee.hex_2b.Thm_GlobalTheory_SplitHecke_isHalf_actO
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt
import Theorems.hex_6c.hex_45.Thm_GlobalTheory_WeilVacMove_isHalf_actO
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
open Formalism.IndefR.Fin.LevelGroupLemmas (resG detAt resG_compl suppAt_resG isDetAt_detAt resG_one resG_mul actO_actO isHalf_actO)
noncomputable section
open GlobalTheory GlobalTheory.TopLevelInv

theorem GlobalTheory.TopLevelInv.omega_conj_vac_low: ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T} (S : GridChoice W U) {t : T} {μ₀ : T}, L.Is μ₀ → t ∈ U → ∀ {Φ : G.Datum} {β : CosFam G t} (j : ℕ) (hj : j + 1 < D.R.m) (k : FinPt G (.top (j + 1))),
    finG (G.V (.top (j + 1))) k ∈ S.levTop t Φ β (j + 1) hj → ∀ e : AE D, IsIdemSum e (locPl G t) →
    ∀ Tm : (WO (G.pS (.top t j : Pair T)) (G.pT (.top t j : Pair T)) → ℂ) →ₗ[ℂ] (WO (G.pS (.top t j : Pair T)) (G.pT (.top t j : Pair T)) → ℂ),
      IsPlaceModel W.ψ (symplO _ _) (heisO W.ψ _ _) e (stdLatO S (.top t j)) 1 (S.Z.vac (.top t j)) Tm →
      W.om (.top t j) (1, (((S.N.u (.top (j + 1)))⁻¹ * k * S.N.u (.top (j + 1)) : FinPt G (.top (j + 1))) : GA D (G.V (.top (j + 1))))) (S.Z.vac (.top t j)) =
        (∏ w : locPl G t, (((locGrid G t w).mu (j + 1) (gdet (kapAt S t j hj k w)) : ℂˣ) : ℂ)) •
          Tm fun x => halfInd e (stdLatO S (.top t j)) (actO _ _ 1⁻¹ (((S.N.u (.top (j + 1)))⁻¹ * k * S.N.u (.top (j + 1)) : FinPt G (.top (j + 1))) : GA D (G.V (.top (j + 1))))⁻¹ x) := by sorry
