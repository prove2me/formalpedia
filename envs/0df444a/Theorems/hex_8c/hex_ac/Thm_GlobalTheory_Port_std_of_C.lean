-- Prove2me | Theorems.hex_8c.hex_ac.Thm_GlobalTheory_Port_std_of_C
-- name    : GlobalTheory.Port.std_of_C
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:53:18.365852+00:00
-- url     : https://prove2.me/theorems/8cac3b52-a634-5a78-b743-a7c903679b35
-- title:
--   Port: std of C
-- statement:
--   The Port construction uses the std of C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/BaseLatticeSelfDualOfLocalEq.lean#L173-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/BaseLatticeSelfDualOfLocalEq.lean#L173-L181

import Mathlib
import Definitions.hex_c3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemberChainFormsLevelPrimeEqMember
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_7f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BaseLatticeSelfDualOfLocalEq
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Port.std_of_C {E : Type} [Field E] (σ : E →+* E) {N : ℕ} (J : Matrix (Fin N) (Fin N) E) (C : GL (Fin N) E)
    (hC : cT σ (C : Matrix (Fin N) (Fin N) E) * (C : Matrix (Fin N) (Fin N) E) = J) :
    cT σ ((C⁻¹ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) * J * ((C⁻¹ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) = 1 := by sorry
