-- Prove2me | Theorems.hex_90.hex_37.Thm_GlobalTheory_HeightCounting_SerMove_GrpsPf_cG_heq
-- name    : GlobalTheory.HeightCounting.SerMove.GrpsPf.cG_heq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T09:42:41.444+00:00
-- url     : https://prove2.me/theorems/90375ac7-1270-5886-972d-63d177632957
-- title:
--   Grps Pf: c G heq
-- statement:
--   The Grps Pf construction uses the c G heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinkedStatesFiniteGroupsLevelsCorrespond.lean#L32-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinkedStatesFiniteGroupsLevelsCorrespond.lean#L32-L61

import Mathlib
import Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
import Definitions.hex_23.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLevelsExtendedDataCorrespondFieldEmbedding
import Definitions.hex_9b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesFiniteGroupsLevelsCorrespond
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_iso
import Theorems.hex_e6.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_iso
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_NRows_Inputs_bc
import Theorems.hex_d3.hex_8f.Thm_GlobalTheory_Published_DiscreteSpectrumGL_iso
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory.HeightCounting.SerMove
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerMove GlobalTheory.HeightCounting.SerMove.GrpsPf

theorem GlobalTheory.HeightCounting.SerMove.GrpsPf.cG_heq (B B' : Base) (h : B'.toPre = B.toPre) (Pg : Finset (Formalism.L2.DIV.Pl B.host.E)) (Pg' : Finset (Formalism.L2.DIV.Pl B'.host.E))
    (hPg : HEq Pg' Pg) (Q Q' : Fin 2 → Type) (hQ : Q = Q') (pw : ∀ k, Q k → Formalism.L2.DIV.Pl B.host.E)
    (pw' : ∀ k, Q' k → Formalism.L2.DIV.Pl B'.host.E) (hpw : HEq pw pw')
    (c : Formalism.L2.DIV.G0 Pg B.R.r ≃* ∀ kv : (Σ k : Fin 2, Q k), GL (Fin B.R.r) (ZMod (B.host.g kv.1)))
    (c' : Formalism.L2.DIV.G0 Pg' B'.R.r ≃* ∀ kv : (Σ k : Fin 2, Q' k), GL (Fin B'.R.r) (ZMod (B'.host.g kv.1)))
    (hc : ∃ (plg : (Σ k : Fin 2, Q k) ≃ Pg) (iso : ∀ kv, ZMod (B.host.g kv.1) ≃+* Formalism.L2.DIV.kP (plg kv).1),
      (∀ kv, ((plg kv : Pg) : Formalism.L2.DIV.Pl B.host.E) = pw kv.1 kv.2) ∧
      ∀ y kv, y (plg kv) = Formalism.UG.bc (iso kv : ZMod (B.host.g kv.1) →+* Formalism.L2.DIV.kP (plg kv).1) (c y kv))
    (hc' : ∃ (plg : (Σ k : Fin 2, Q' k) ≃ Pg') (iso : ∀ kv, ZMod (B'.host.g kv.1) ≃+* Formalism.L2.DIV.kP (plg kv).1),
      (∀ kv, ((plg kv : Pg') : Formalism.L2.DIV.Pl B'.host.E) = pw' kv.1 kv.2) ∧
      ∀ y kv, y (plg kv) = Formalism.UG.bc (iso kv : ZMod (B'.host.g kv.1) →+* Formalism.L2.DIV.kP (plg kv).1) (c' y kv)) :
    HEq c c' := by sorry
