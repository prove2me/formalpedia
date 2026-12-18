-- Prove2me | Theorems.hex_66.hex_a6.Thm_GlobalTheory_CompanionTheory_IwDcosFin_dcos_finite_support_iwGL
-- name    : GlobalTheory.CompanionTheory.IwDcosFin.dcos_finite_support_iwGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:12:28.657637+00:00
-- url     : https://prove2.me/theorems/66a623a8-495b-5670-a14c-e2e8dc59cc50
-- title:
--   Iw Dcos Fin: dcos finite support iw GL
-- statement:
--   The Iw Dcos Fin construction uses the dcos finite support iw GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriDoubleCosetFinite.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriDoubleCosetFinite.lean#L25-L38

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_e4.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetFinite
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwDcosFin

theorem GlobalTheory.CompanionTheory.IwDcosFin.dcos_finite_support_iwGL : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E) (a : ℕ) (t : GLw a w),
    (Function.support fun q : GLw a w ⧸ iwGL a w => dcos a w t q.out).Finite ∧ IsOpen (iwGL a w : Set (GLw a w)) ∧
      IsCompact (iwGL a w : Set (GLw a w)) ∧ iwGL a w ≤ GlobalTheory.LFun.KGL w a ∧
      (iwGL a w).relIndex (GlobalTheory.LFun.KGL w a) ≠ 0 := by sorry
